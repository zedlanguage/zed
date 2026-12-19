/-
  Zero-Trust Lean 4 Proofs:
  (1) Pure-Zed Linker Identical Code Folding (`MergeFunctions`, `zed/backend/link/icf_relax.zed`
      and `icf.zed`): alpha-equivalence congruence, `@cryptosafe`/address-taken/non-text
      isolation, observable execution semantics preservation, and code-size monotonicity.
  (2) `MachBuffer` Short-Branch Relaxation Fixpoint (`rel8`/`rel32` for x86-64 and
      `B.cond`/`CBZ`/`CBNZ`/`B` for AArch64): monotone width upgrades, no oscillation,
      termination in at most `|branches|` rounds, exact two's-complement encode/decode
      round-trips, trampoline semantics, and exact target PC displacements.
-/
namespace ZedVerify.IcfShortBranchSound

/-! ## 1. Identical Code Folding (`MergeFunctions`) Congruence & Code Size -/

inductive SectionKind where
  | text
  | rodata
  | data
  deriving DecidableEq, Repr

inductive RelTarget where
  | atom (id : Nat)
  | external (sym : Nat)
  | selfRef
  deriving DecidableEq, Repr

structure Reloc where
  off : Nat
  kind : Nat
  addend : Int
  target : RelTarget
  deriving DecidableEq, Repr

structure UnwindInfo where
  prolog : Nat
  frame : Nat
  fp : Nat
  deriving DecidableEq, Repr

structure FnAtom where
  sect : SectionKind
  bytes : List Nat
  align : Nat
  wasmType : Nat
  unwind : Option UnwindInfo
  relocs : List Reloc
  pinned : Bool
  cryptosafe : Bool
  addrTaken : Bool
  deriving DecidableEq, Repr

def FnAtom.isPinned (a : FnAtom) : Bool :=
  a.pinned || a.cryptosafe || a.addrTaken || decide (a.sect ≠ SectionKind.text)

def normRelTarget (canon : Nat → Nat) (owner : Nat) : RelTarget → RelTarget
  | RelTarget.atom t => if t == owner then RelTarget.selfRef else RelTarget.atom (canon t)
  | RelTarget.external s => RelTarget.external s
  | RelTarget.selfRef => RelTarget.selfRef

def normReloc (canon : Nat → Nat) (owner : Nat) (r : Reloc) : Reloc :=
  { r with target := normRelTarget canon owner r.target }

def rewriteRelTarget (canon : Nat → Nat) : RelTarget → RelTarget
  | RelTarget.atom t => RelTarget.atom (canon t)
  | RelTarget.external s => RelTarget.external s
  | RelTarget.selfRef => RelTarget.selfRef

def rewriteReloc (canon : Nat → Nat) (r : Reloc) : Reloc :=
  { r with target := rewriteRelTarget canon r.target }

def rewriteAtom (canon : Nat → Nat) (a : FnAtom) : FnAtom :=
  { a with relocs := a.relocs.map (rewriteReloc canon) }

def rewriteProg (prog : Nat → FnAtom) (canon : Nat → Nat) : Nat → FnAtom :=
  fun id => rewriteAtom canon (prog id)

def IsIdempotent (canon : Nat → Nat) : Prop :=
  ∀ a, canon (canon a) = canon a

def PreservesPinned (prog : Nat → FnAtom) (canon : Nat → Nat) : Prop :=
  ∀ a, (prog a).isPinned = true → canon a = a

def AlphaEquiv (prog : Nat → FnAtom) (canon : Nat → Nat) (a b : Nat) : Prop :=
  (prog a).sect = SectionKind.text ∧
  (prog b).sect = SectionKind.text ∧
  (prog a).bytes = (prog b).bytes ∧
  (prog a).align = (prog b).align ∧
  (prog a).wasmType = (prog b).wasmType ∧
  (prog a).unwind = (prog b).unwind ∧
  (prog a).relocs.map (normReloc canon a) = (prog b).relocs.map (normReloc canon b)

structure ValidIcfCanon (prog : Nat → FnAtom) (canon : Nat → Nat) : Prop where
  idemp : IsIdempotent canon
  pins : PreservesPinned prog canon
  equiv_folded : ∀ a, canon a ≠ a → AlphaEquiv prog canon a (canon a)

/-- Theorem 1: Normalizing a self-referential relocation target is invariant. -/
theorem normRelTarget_self_id (canon : Nat → Nat) (owner : Nat) :
    normRelTarget canon owner RelTarget.selfRef = RelTarget.selfRef := rfl
/--
info: 'ZedVerify.IcfShortBranchSound.normRelTarget_self_id' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.normRelTarget_self_id

/-- Theorem 2: `AlphaEquiv` is reflexive on `.text` atoms. -/
theorem alphaEquiv_refl (prog : Nat → FnAtom) (canon : Nat → Nat) (a : Nat)
    (ht : (prog a).sect = SectionKind.text) :
    AlphaEquiv prog canon a a :=
  ⟨ht, ht, rfl, rfl, rfl, rfl, rfl⟩
/--
info: 'ZedVerify.IcfShortBranchSound.alphaEquiv_refl' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.alphaEquiv_refl

/-- Theorem 3: `AlphaEquiv` is symmetric. -/
theorem alphaEquiv_symm (prog : Nat → FnAtom) (canon : Nat → Nat) (a b : Nat)
    (h : AlphaEquiv prog canon a b) :
    AlphaEquiv prog canon b a := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨h2, h1, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm⟩
/--
info: 'ZedVerify.IcfShortBranchSound.alphaEquiv_symm' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.alphaEquiv_symm

/-- Theorem 4: `AlphaEquiv` is transitive. -/
theorem alphaEquiv_trans (prog : Nat → FnAtom) (canon : Nat → Nat) (a b c : Nat)
    (hab : AlphaEquiv prog canon a b) (hbc : AlphaEquiv prog canon b c) :
    AlphaEquiv prog canon a c := by
  rcases hab with ⟨h1, _, h3, h4, h5, h6, h7⟩
  rcases hbc with ⟨_, h2', h3', h4', h5', h6', h7'⟩
  exact ⟨h1, h2', h3.trans h3', h4.trans h4', h5.trans h5', h6.trans h6', h7.trans h7'⟩
/--
info: 'ZedVerify.IcfShortBranchSound.alphaEquiv_trans' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.alphaEquiv_trans

/-- Theorem 5: Valid ICF strictly isolates `@cryptosafe` atoms (never folded). -/
theorem validIcf_preserves_cryptosafe (prog : Nat → FnAtom) (canon : Nat → Nat)
    (hv : ValidIcfCanon prog canon) (a : Nat) (hc : (prog a).cryptosafe = true) :
    canon a = a := by
  apply hv.pins a
  simp [FnAtom.isPinned, hc]
/--
info: 'ZedVerify.IcfShortBranchSound.validIcf_preserves_cryptosafe' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.validIcf_preserves_cryptosafe

/-- Theorem 6: Valid ICF preserves distinct addresses for address-taken / exported atoms. -/
theorem validIcf_preserves_addrTaken (prog : Nat → FnAtom) (canon : Nat → Nat)
    (hv : ValidIcfCanon prog canon) (a : Nat) (ha : (prog a).addrTaken = true) :
    canon a = a := by
  apply hv.pins a
  simp [FnAtom.isPinned, ha]
/--
info: 'ZedVerify.IcfShortBranchSound.validIcf_preserves_addrTaken' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.validIcf_preserves_addrTaken

/-- Theorem 7: Valid ICF never folds non-`.text` atoms (`.rodata` / `.data`). -/
theorem validIcf_preserves_nonText (prog : Nat → FnAtom) (canon : Nat → Nat)
    (hv : ValidIcfCanon prog canon) (a : Nat) (hnt : (prog a).sect ≠ SectionKind.text) :
    canon a = a := by
  apply hv.pins a
  simp [FnAtom.isPinned, hnt]
/--
info: 'ZedVerify.IcfShortBranchSound.validIcf_preserves_nonText' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.validIcf_preserves_nonText

/-- Theorem 8: Rewriting an atom relocation under an idempotent `canon` lands on a fixed point. -/
theorem validIcf_rewrite_idempotent (prog : Nat → FnAtom) (canon : Nat → Nat)
    (hv : ValidIcfCanon prog canon) (r : Reloc) :
    rewriteReloc canon (rewriteReloc canon r) = rewriteReloc canon r := by
  cases h : r.target with
  | atom t => simp [rewriteReloc, rewriteRelTarget, h, hv.idemp t]
  | external s => simp [rewriteReloc, rewriteRelTarget, h]
  | selfRef => simp [rewriteReloc, rewriteRelTarget, h]
/--
info: 'ZedVerify.IcfShortBranchSound.validIcf_rewrite_idempotent' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.validIcf_rewrite_idempotent

/-! ### Operational Semantics & Congruence Proof -/

def evalRelocs (stepRel : Nat → Nat → Int → Nat → Nat → Nat)
    (extEval : Nat → Nat → Nat)
    (callAtom : Nat → Nat → Nat) (owner : Nat) : List Reloc → Nat → Nat
  | [], st => st
  | r :: rs, st =>
      let res := match r.target with
        | RelTarget.atom t => callAtom t st
        | RelTarget.selfRef => callAtom owner st
        | RelTarget.external s => extEval s st
      evalRelocs stepRel extEval callAtom owner rs (stepRel r.off r.kind r.addend res st)

def evalAtom (prog : Nat → FnAtom)
    (stepBytes : List Nat → Nat → Nat)
    (stepRel : Nat → Nat → Int → Nat → Nat → Nat)
    (extEval : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, st => st
  | fuel + 1, a, st =>
      let st1 := stepBytes (prog a).bytes st
      evalRelocs stepRel extEval (evalAtom prog stepBytes stepRel extEval fuel) a (prog a).relocs st1

private theorem evalRelocs_congr
    (stepRel : Nat → Nat → Int → Nat → Nat → Nat)
    (extEval : Nat → Nat → Nat)
    (callA callB : Nat → Nat → Nat)
    (canon : Nat → Nat) (a : Nat)
    (hidemp : IsIdempotent canon)
    (hcall : ∀ t s, callA (canon t) s = callB t s)
    (rs1 rs2 : List Reloc)
    (hnorm : rs1.map (normReloc canon a) = rs2.map (normReloc canon (canon a)))
    (st : Nat) :
    evalRelocs stepRel extEval callA (canon a) (rs2.map (rewriteReloc canon)) st =
      evalRelocs stepRel extEval callB a rs1 st := by
  induction rs1 generalizing rs2 st with
  | nil =>
      cases rs2 with
      | nil => rfl
      | cons _ _ => simp at hnorm
  | cons r1 t1 ih =>
      cases rs2 with
      | nil => simp at hnorm
      | cons r2 t2 =>
          simp only [List.map_cons, List.cons.injEq] at hnorm
          rcases hnorm with ⟨hr, ht⟩
          have hoff : r1.off = r2.off := congrArg (fun r => r.off) hr
          have hkind : r1.kind = r2.kind := congrArg (fun r => r.kind) hr
          have hadd : r1.addend = r2.addend := congrArg (fun r => r.addend) hr
          have htgt : normRelTarget canon a r1.target = normRelTarget canon (canon a) r2.target :=
            congrArg (fun r => r.target) hr
          simp only [List.map_cons, evalRelocs, rewriteReloc]
          have hres :
              (match rewriteRelTarget canon r2.target with
                | RelTarget.atom t => callA t st
                | RelTarget.selfRef => callA (canon a) st
                | RelTarget.external s => extEval s st) =
              (match r1.target with
                | RelTarget.atom t => callB t st
                | RelTarget.selfRef => callB a st
                | RelTarget.external s => extEval s st) := by
            cases hr1 : r1.target with
            | external s1 =>
                cases hr2 : r2.target with
                | external s2 =>
                    simp [hr1, hr2, normRelTarget] at htgt
                    simp [rewriteRelTarget, htgt]
                | selfRef => simp [hr1, hr2, normRelTarget] at htgt
                | atom t2 =>
                    simp [hr1, hr2, normRelTarget] at htgt
                    split at htgt <;> simp at htgt
            | selfRef =>
                cases hr2 : r2.target with
                | selfRef => simp [rewriteRelTarget, hcall a st]
                | external s2 => simp [hr1, hr2, normRelTarget] at htgt
                | atom t2 =>
                    simp [hr1, hr2, normRelTarget] at htgt
                    subst htgt
                    simp [rewriteRelTarget, hidemp a, hcall a st]
            | atom t1 =>
                cases hr2 : r2.target with
                | external s2 =>
                    simp [hr1, hr2, normRelTarget] at htgt
                    split at htgt <;> simp at htgt
                | selfRef =>
                    simp [hr1, hr2, normRelTarget] at htgt
                    subst htgt
                    simp [rewriteRelTarget, hcall t1 st]
                | atom t2 =>
                    simp [hr1, hr2, normRelTarget] at htgt
                    split at htgt <;> split at htgt
                    · rename_i h1 h2
                      subst h1; subst h2
                      simp [rewriteRelTarget, hidemp t1, hcall t1 st]
                    · simp at htgt
                    · simp at htgt
                    · simp only [RelTarget.atom.injEq] at htgt
                      simp [rewriteRelTarget, ← htgt, hcall t1 st]
          rw [← hoff, ← hkind, ← hadd, hres]
          exact ih t2 ht _

/-- Theorem 9: Main ICF congruence theorem — folding alpha-equivalent functions with identical
    normalized relocation signatures preserves observable execution semantics for all fuel. -/
theorem icf_congruence_eval (prog : Nat → FnAtom) (canon : Nat → Nat)
    (stepBytes : List Nat → Nat → Nat)
    (stepRel : Nat → Nat → Int → Nat → Nat → Nat)
    (extEval : Nat → Nat → Nat)
    (hv : ValidIcfCanon prog canon) :
    ∀ fuel a st,
      evalAtom (rewriteProg prog canon) stepBytes stepRel extEval fuel (canon a) st =
        evalAtom prog stepBytes stepRel extEval fuel a st := by
  intro fuel
  induction fuel with
  | zero => intro a st; rfl
  | succ f ih =>
      intro a st
      simp only [evalAtom, rewriteProg, rewriteAtom]
      by_cases hca : canon a = a
      · rw [hca]
        have hnorm : (prog a).relocs.map (normReloc canon a) =
            (prog a).relocs.map (normReloc canon (canon a)) := by rw [hca]
        have hrel := evalRelocs_congr stepRel extEval
          (evalAtom (rewriteProg prog canon) stepBytes stepRel extEval f)
          (evalAtom prog stepBytes stepRel extEval f)
          canon a hv.idemp ih (prog a).relocs (prog a).relocs hnorm (stepBytes (prog a).bytes st)
        rw [hca] at hrel
        exact hrel
      · have heq := hv.equiv_folded a hca
        rcases heq with ⟨_, _, hbytes, _, _, _, hrels⟩
        rw [← hbytes]
        exact evalRelocs_congr stepRel extEval
          (evalAtom (rewriteProg prog canon) stepBytes stepRel extEval f)
          (evalAtom prog stepBytes stepRel extEval f)
          canon a hv.idemp ih (prog a).relocs (prog (canon a)).relocs hrels
          (stepBytes (prog a).bytes st)
/--
info: 'ZedVerify.IcfShortBranchSound.icf_congruence_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.icf_congruence_eval

/-- Theorem 10: A pinned entry point executes identically after ICF without changing its atom ID. -/
theorem icf_congruence_pinned_entry (prog : Nat → FnAtom) (canon : Nat → Nat)
    (stepBytes : List Nat → Nat → Nat)
    (stepRel : Nat → Nat → Int → Nat → Nat → Nat)
    (extEval : Nat → Nat → Nat)
    (hv : ValidIcfCanon prog canon) (entry : Nat) (hpin : (prog entry).pinned = true)
    (fuel st : Nat) :
    evalAtom (rewriteProg prog canon) stepBytes stepRel extEval fuel entry st =
      evalAtom prog stepBytes stepRel extEval fuel entry st := by
  have hce : canon entry = entry := by
    apply hv.pins entry
    simp [FnAtom.isPinned, hpin]
  have h := icf_congruence_eval prog canon stepBytes stepRel extEval hv fuel entry st
  rw [hce] at h
  exact h
/--
info: 'ZedVerify.IcfShortBranchSound.icf_congruence_pinned_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.icf_congruence_pinned_entry

/-! ### Code-Size Monotonicity & Strict Reduction -/

def totalTextBytes : List (Nat × FnAtom) → Nat
  | [] => 0
  | (_, a) :: rest =>
      (if a.sect == SectionKind.text then a.bytes.length else 0) + totalTextBytes rest

def liveTextBytes (canon : Nat → Nat) : List (Nat × FnAtom) → Nat
  | [] => 0
  | (id, a) :: rest =>
      (if a.sect == SectionKind.text && canon id == id then a.bytes.length else 0) +
        liveTextBytes canon rest

def foldedTextBytes (canon : Nat → Nat) : List (Nat × FnAtom) → Nat
  | [] => 0
  | (id, a) :: rest =>
      (if a.sect == SectionKind.text && !(canon id == id) then a.bytes.length else 0) +
        foldedTextBytes canon rest

/-- Theorem 11: Exact conservation law: live `.text` bytes + folded bytes = original `.text` bytes. -/
theorem icf_bytes_saved_exact (canon : Nat → Nat) (atoms : List (Nat × FnAtom)) :
    liveTextBytes canon atoms + foldedTextBytes canon atoms = totalTextBytes atoms := by
  induction atoms with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨id, a⟩
      simp only [liveTextBytes, foldedTextBytes, totalTextBytes]
      cases (a.sect == SectionKind.text) <;> cases (canon id == id) <;> simp <;> omega
/--
info: 'ZedVerify.IcfShortBranchSound.icf_bytes_saved_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.icf_bytes_saved_exact

/-- Theorem 12: ICF never increases `.text` code size (`liveTextBytes ≤ totalTextBytes`). -/
theorem icf_code_size_le (canon : Nat → Nat) (atoms : List (Nat × FnAtom)) :
    liveTextBytes canon atoms ≤ totalTextBytes atoms := by
  have h := icf_bytes_saved_exact canon atoms
  omega
/--
info: 'ZedVerify.IcfShortBranchSound.icf_code_size_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.icf_code_size_le

/-- Theorem 13: Folding at least one non-empty `.text` atom strictly decreases `.text` code size. -/
theorem icf_code_size_strict_decrease (canon : Nat → Nat) (atoms : List (Nat × FnAtom))
    (id : Nat) (a : FnAtom)
    (hmem : (id, a) ∈ atoms)
    (hsec : a.sect = SectionKind.text)
    (hfold : canon id ≠ id)
    (hpos : 0 < a.bytes.length) :
    liveTextBytes canon atoms < totalTextBytes atoms := by
  have hfold_pos : 0 < foldedTextBytes canon atoms := by
    induction atoms with
    | nil => cases hmem
    | cons hd tl ih =>
        rcases hd with ⟨id', a'⟩
        simp only [List.mem_cons] at hmem
        simp only [foldedTextBytes]
        rcases hmem with heq | htl
        · rcases heq with ⟨rfl, rfl⟩
          have hb : (a.sect == SectionKind.text && !(canon id == id)) = true := by
            simp [hsec, hfold]
          simp [hb]
          omega
        · have htl_pos := ih htl
          omega
  have hexact := icf_bytes_saved_exact canon atoms
  omega
/--
info: 'ZedVerify.IcfShortBranchSound.icf_code_size_strict_decrease' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.icf_code_size_strict_decrease

/-- Theorem 14 (Negative Control): Two `.text` atoms with distinct bytes are not `AlphaEquiv`. -/
theorem icf_neg_control_distinct_bytes :
    let a0 : FnAtom := ⟨.text, [0xC3], 1, 0, none, [], false, false, false⟩
    let a1 : FnAtom := ⟨.text, [0x90, 0xC3], 1, 0, none, [], false, false, false⟩
    let prog : Nat → FnAtom := fun i => if i == 0 then a0 else a1
    ¬ AlphaEquiv prog id 0 1 := by
  intro a0 a1 prog h
  rcases h with ⟨_, _, hbytes, _, _, _, _⟩
  simp [prog, a0, a1] at hbytes
/--
info: 'ZedVerify.IcfShortBranchSound.icf_neg_control_distinct_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.icf_neg_control_distinct_bytes

/-! ## 2. `MachBuffer` Short-Branch Relaxation Fixpoint (x86-64 & AArch64) -/

def longCount : List Bool → Nat
  | [] => 0
  | true :: rest => 1 + longCount rest
  | false :: rest => longCount rest

def shortCount : List Bool → Nat
  | [] => 0
  | false :: rest => 1 + shortCount rest
  | true :: rest => shortCount rest

/-- Theorem 15: Partition identity: `shortCount flags + longCount flags = flags.length`. -/
theorem shortCount_add_longCount (flags : List Bool) :
    shortCount flags + longCount flags = flags.length := by
  induction flags with
  | nil => rfl
  | cons b tl ih =>
      cases b <;> simp [shortCount, longCount] <;> omega
/--
info: 'ZedVerify.IcfShortBranchSound.shortCount_add_longCount' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.shortCount_add_longCount

def FlagsLe (f1 f2 : List Bool) : Prop :=
  f1.length = f2.length ∧ ∀ (i : Nat), f1[i]? = some true → f2[i]? = some true

def relaxStepAux (needsLong : List Bool → Nat → Bool) (orig : List Bool) :
    Nat → List Bool → List Bool
  | _, [] => []
  | idx, b :: rest => (b || needsLong orig idx) :: relaxStepAux needsLong orig (idx + 1) rest

def relaxStep (needsLong : List Bool → Nat → Bool) (flags : List Bool) : List Bool :=
  relaxStepAux needsLong flags 0 flags

def relaxIter (needsLong : List Bool → Nat → Bool) : Nat → List Bool → List Bool
  | 0, flags => flags
  | k + 1, flags => relaxIter needsLong k (relaxStep needsLong flags)

private theorem relaxStepAux_length (needsLong : List Bool → Nat → Bool) (orig : List Bool)
    (idx : Nat) (xs : List Bool) :
    (relaxStepAux needsLong orig idx xs).length = xs.length := by
  induction xs generalizing idx with
  | nil => rfl
  | cons b tl ih => simp [relaxStepAux, ih]

private theorem relaxStepAux_getElem? (needsLong : List Bool → Nat → Bool) (orig : List Bool)
    (idx : Nat) (xs : List Bool) (i : Nat) :
    (relaxStepAux needsLong orig idx xs)[i]? =
      (xs[i]?).map (fun b => b || needsLong orig (idx + i)) := by
  induction xs generalizing idx i with
  | nil => simp [relaxStepAux]
  | cons b tl ih =>
      cases i with
      | zero => simp [relaxStepAux]
      | succ j =>
          simp only [relaxStepAux, List.getElem?_cons_succ]
          rw [ih (idx + 1) j]
          have hadd : idx + 1 + j = idx + (j + 1) := by omega
          rw [hadd]

/-- Theorem 16: Width upgrades are monotone (`FlagsLe flags (relaxStep needsLong flags)`):
    a branch promoted to long never downgrades back to short. -/
theorem relaxStep_monotone (needsLong : List Bool → Nat → Bool) (flags : List Bool) :
    FlagsLe flags (relaxStep needsLong flags) := by
  refine ⟨(relaxStepAux_length needsLong flags 0 flags).symm, ?_⟩
  intro i hi
  simp only [relaxStep, relaxStepAux_getElem?, hi, Option.map_some, Bool.true_or]
/--
info: 'ZedVerify.IcfShortBranchSound.relaxStep_monotone' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.relaxStep_monotone

/-- Theorem 17: No oscillation across any number of relaxation rounds (`FlagsLe` is transitive
    across `relaxIter`). -/
theorem relaxIter_monotone (needsLong : List Bool → Nat → Bool) (k : Nat) (flags : List Bool) :
    FlagsLe flags (relaxIter needsLong k flags) := by
  induction k generalizing flags with
  | zero => exact ⟨rfl, fun _ h => h⟩
  | succ k ih =>
      have h1 := relaxStep_monotone needsLong flags
      have h2 := ih (relaxStep needsLong flags)
      exact ⟨h1.1.trans h2.1, fun i hi => h2.2 i (h1.2 i hi)⟩
/--
info: 'ZedVerify.IcfShortBranchSound.relaxIter_monotone' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.relaxIter_monotone

private theorem relaxStepAux_shortCount_le (needsLong : List Bool → Nat → Bool) (orig : List Bool)
    (idx : Nat) (xs : List Bool) :
    shortCount (relaxStepAux needsLong orig idx xs) ≤ shortCount xs := by
  induction xs generalizing idx with
  | nil => simp [relaxStepAux]
  | cons b tl ih =>
      have htl := ih (idx + 1)
      cases b <;> cases hnl : needsLong orig idx <;> simp [relaxStepAux, shortCount, hnl] <;> omega

private theorem relaxStepAux_shortCount_lt (needsLong : List Bool → Nat → Bool) (orig : List Bool)
    (idx : Nat) (xs : List Bool)
    (hne : relaxStepAux needsLong orig idx xs ≠ xs) :
    shortCount (relaxStepAux needsLong orig idx xs) < shortCount xs := by
  induction xs generalizing idx with
  | nil => exact absurd rfl hne
  | cons b tl ih =>
      cases b with
      | true =>
          simp only [relaxStepAux, Bool.true_or] at hne ⊢
          have htl_ne : relaxStepAux needsLong orig (idx + 1) tl ≠ tl := by
            intro heq; apply hne; rw [heq]
          simp only [shortCount]
          exact ih (idx + 1) htl_ne
      | false =>
          cases hnl : needsLong orig idx with
          | true =>
              have hle := relaxStepAux_shortCount_le needsLong orig (idx + 1) tl
              simp [relaxStepAux, hnl, shortCount]
              omega
          | false =>
              simp only [relaxStepAux, hnl, Bool.false_or] at hne ⊢
              have htl_ne : relaxStepAux needsLong orig (idx + 1) tl ≠ tl := by
                intro heq; apply hne; rw [heq]
              have hlt := ih (idx + 1) htl_ne
              simp only [shortCount]
              omega

/-- Theorem 18: Every non-trivial relaxation round strictly increases `longCount`
    (equivalently, strictly decreases `shortCount`). -/
theorem relaxStep_strict_progress (needsLong : List Bool → Nat → Bool) (flags : List Bool)
    (hne : relaxStep needsLong flags ≠ flags) :
    longCount flags < longCount (relaxStep needsLong flags) := by
  have hlt := relaxStepAux_shortCount_lt needsLong flags 0 flags hne
  have hlen : (relaxStep needsLong flags).length = flags.length :=
    relaxStepAux_length needsLong flags 0 flags
  have hp1 := shortCount_add_longCount flags
  have hp2 := shortCount_add_longCount (relaxStep needsLong flags)
  simp only [relaxStep] at hlen hp2 ⊢
  omega
/--
info: 'ZedVerify.IcfShortBranchSound.relaxStep_strict_progress' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.relaxStep_strict_progress

private theorem relaxIter_fixpoint (needsLong : List Bool → Nat → Bool) (k : Nat)
    (flags : List Bool) (hfix : relaxStep needsLong flags = flags) :
    relaxIter needsLong k flags = flags := by
  induction k with
  | zero => rfl
  | succ k ih => simp [relaxIter, hfix, ih]

private theorem relaxIter_terminates_by_shortCount (needsLong : List Bool → Nat → Bool)
    (k : Nat) (flags : List Bool) (hbound : shortCount flags ≤ k) :
    relaxStep needsLong (relaxIter needsLong k flags) = relaxIter needsLong k flags := by
  induction k generalizing flags with
  | zero =>
      have hsc : shortCount flags = 0 := by omega
      by_cases hfix : relaxStep needsLong flags = flags
      · simp [relaxIter, hfix]
      · have hlt : shortCount (relaxStep needsLong flags) < shortCount flags :=
          relaxStepAux_shortCount_lt needsLong flags 0 flags hfix
        omega
  | succ k ih =>
      by_cases hfix : relaxStep needsLong flags = flags
      · rw [relaxIter_fixpoint needsLong (k + 1) flags hfix, hfix]
      · simp only [relaxIter]
        have hlt : shortCount (relaxStep needsLong flags) < shortCount flags :=
          relaxStepAux_shortCount_lt needsLong flags 0 flags hfix
        exact ih (relaxStep needsLong flags) (by omega)

/-- Theorem 19: Main termination theorem — monotone branch relaxation reaches a fixpoint
    in at most `shortCount flags` rounds (`≤ |branches|`). -/
theorem relax_terminates_within_short_count (needsLong : List Bool → Nat → Bool)
    (flags : List Bool) :
    relaxStep needsLong (relaxIter needsLong (shortCount flags) flags) =
      relaxIter needsLong (shortCount flags) flags :=
  relaxIter_terminates_by_shortCount needsLong (shortCount flags) flags (Nat.le_refl _)
/--
info: 'ZedVerify.IcfShortBranchSound.relax_terminates_within_short_count' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.relax_terminates_within_short_count

private theorem shortCount_replicate_false (n : Nat) :
    shortCount (List.replicate n false) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, shortCount, ih]; omega

/-- Theorem 20: Starting from all-short branches (`List.replicate B false`), relaxation reaches
    a fixpoint in at most `B = |branches|` rounds. -/
theorem relax_from_all_short_fixpoint (needsLong : List Bool → Nat → Bool) (B : Nat) :
    relaxStep needsLong (relaxIter needsLong B (List.replicate B false)) =
      relaxIter needsLong B (List.replicate B false) := by
  have h := relax_terminates_within_short_count needsLong (List.replicate B false)
  rw [shortCount_replicate_false] at h
  exact h
/--
info: 'ZedVerify.IcfShortBranchSound.relax_from_all_short_fixpoint' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.relax_from_all_short_fixpoint

/-- Theorem 21: At any fixpoint of `relaxStep`, every branch remaining short (`flags[i]? = some false`)
    satisfies `needsLong flags i = false` (fits its short encoding). -/
theorem relax_fixpoint_short_branches_fit (needsLong : List Bool → Nat → Bool)
    (flags : List Bool) (hfix : relaxStep needsLong flags = flags)
    (i : Nat) (hshort : flags[i]? = some false) :
    needsLong flags i = false := by
  have hget : (relaxStep needsLong flags)[i]? = flags[i]? := congrArg (fun l => l[i]?) hfix
  simp only [relaxStep, relaxStepAux_getElem?, hshort, Option.map_some, Bool.false_or, Nat.zero_add,
    Option.some.injEq] at hget
  exact hget
/--
info: 'ZedVerify.IcfShortBranchSound.relax_fixpoint_short_branches_fit' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.relax_fixpoint_short_branches_fit

/-! ## 3. x86-64 `rel8`/`rel32` Encoding, Decoding & Exact Target PC Displacements -/

def fitsRel8 (d : Int) : Bool := decide (-128 ≤ d ∧ d ≤ 127)
def fitsRel32 (d : Int) : Bool := decide (-2147483648 ≤ d ∧ d ≤ 2147483647)

def encRel8 (d : Int) : Nat := (d % 256).toNat
def decRel8 (b : Nat) : Int :=
  let m := b % 256
  if m ≥ 128 then (m : Int) - 256 else (m : Int)

def encRel32 (d : Int) : Nat := (d % 4294967296).toNat
def decRel32 (u : Nat) : Int :=
  let m := u % 4294967296
  if m ≥ 2147483648 then (m : Int) - 4294967296 else (m : Int)

/-- Theorem 22: x86-64 `rel8` two's-complement encode/decode is exact for all `d ∈ [-128, 127]`. -/
theorem x64_rel8_roundtrip (d : Int) (h : fitsRel8 d = true) :
    decRel8 (encRel8 d) = d := by
  simp only [fitsRel8, decide_eq_true_eq] at h
  simp only [decRel8, encRel8]
  omega
/--
info: 'ZedVerify.IcfShortBranchSound.x64_rel8_roundtrip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.x64_rel8_roundtrip

/-- Theorem 23: x86-64 `rel32` two's-complement encode/decode is exact for all `d ∈ [-2^31, 2^31-1]`. -/
theorem x64_rel32_roundtrip (d : Int) (h : fitsRel32 d = true) :
    decRel32 (encRel32 d) = d := by
  simp only [fitsRel32, decide_eq_true_eq] at h
  simp only [decRel32, encRel32]
  omega
/--
info: 'ZedVerify.IcfShortBranchSound.x64_rel32_roundtrip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.x64_rel32_roundtrip

/-- Theorem 24: x86-64 short/long branch target PC resolution is exact:
    `pos + insnLen + decode(encode(tgt - (pos + insnLen))) = tgt`. -/
theorem x64_branch_pc_exact (pos insnLen tgt : Int) (isLong : Bool)
    (hfit : if isLong then fitsRel32 (tgt - (pos + insnLen)) = true
            else fitsRel8 (tgt - (pos + insnLen)) = true) :
    pos + insnLen + (if isLong then decRel32 (encRel32 (tgt - (pos + insnLen)))
                     else decRel8 (encRel8 (tgt - (pos + insnLen)))) = tgt := by
  cases isLong with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hfit ⊢
      rw [x64_rel8_roundtrip _ hfit]; omega
  | true =>
      simp only [↓reduceIte] at hfit ⊢
      rw [x64_rel32_roundtrip _ hfit]; omega
/--
info: 'ZedVerify.IcfShortBranchSound.x64_branch_pc_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.x64_branch_pc_exact

/-- Theorem 25: Exact x86-64 `rel8` forward (`+127`/`+128`) and backward (`-128`/`-129`) boundaries. -/
theorem x64_rel8_exact_boundaries :
    fitsRel8 127 = true ∧ fitsRel8 128 = false ∧
    fitsRel8 (-128) = true ∧ fitsRel8 (-129) = false := by
  decide
/--
info: 'ZedVerify.IcfShortBranchSound.x64_rel8_exact_boundaries' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.x64_rel8_exact_boundaries

/-! ## 4. AArch64 `B.cond`/`CBZ`/`CBNZ`/`B` (`imm19` / `imm26` Trampoline) Soundness -/

def fitsImm19 (disp : Int) : Bool :=
  decide (disp % 4 = 0 ∧ -262144 ≤ disp / 4 ∧ disp / 4 ≤ 262143)

def fitsImm26 (disp : Int) : Bool :=
  decide (disp % 4 = 0 ∧ -33554432 ≤ disp / 4 ∧ disp / 4 ≤ 33554431)

def encImm19 (disp : Int) : Nat := ((disp / 4) % 524288).toNat
def decImm19Bytes (raw : Nat) : Int :=
  let m := raw % 524288
  (if m ≥ 262144 then (m : Int) - 524288 else (m : Int)) * 4

def encImm26 (disp : Int) : Nat := ((disp / 4) % 67108864).toNat
def decImm26Bytes (raw : Nat) : Int :=
  let m := raw % 67108864
  (if m ≥ 33554432 then (m : Int) - 67108864 else (m : Int)) * 4

/-- Theorem 26: AArch64 `imm19` (`B.cond`/`CBZ`/`CBNZ`) encode/decode round-trip is exact
    for all 4-byte-aligned displacements in `[-1 MiB, +1 MiB - 4]`. -/
theorem a64_imm19_roundtrip (disp : Int) (h : fitsImm19 disp = true) :
    decImm19Bytes (encImm19 disp) = disp := by
  simp only [fitsImm19, decide_eq_true_eq] at h
  simp only [decImm19Bytes, encImm19]
  omega
/--
info: 'ZedVerify.IcfShortBranchSound.a64_imm19_roundtrip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.a64_imm19_roundtrip

/-- Theorem 27: AArch64 `imm26` (`B`) encode/decode round-trip is exact
    for all 4-byte-aligned displacements in `[-128 MiB, +128 MiB - 4]`. -/
theorem a64_imm26_roundtrip (disp : Int) (h : fitsImm26 disp = true) :
    decImm26Bytes (encImm26 disp) = disp := by
  simp only [fitsImm26, decide_eq_true_eq] at h
  simp only [decImm26Bytes, encImm26]
  omega
/--
info: 'ZedVerify.IcfShortBranchSound.a64_imm26_roundtrip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.a64_imm26_roundtrip

/-- Theorem 28: AArch64 short conditional branch (`B.cond`/`CBZ`/`CBNZ`) lands on exact target PC. -/
theorem a64_short_cond_pc_exact (pos tgt : Int) (h : fitsImm19 (tgt - pos) = true) :
    pos + decImm19Bytes (encImm19 (tgt - pos)) = tgt := by
  rw [a64_imm19_roundtrip _ h]; omega
/--
info: 'ZedVerify.IcfShortBranchSound.a64_short_cond_pc_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.a64_short_cond_pc_exact

/-- Theorem 29: AArch64 relaxed 8-byte trampoline (`[inv_cond +8; B imm26]` at `pos`, `pos + 4`)
    preserves exact taken target `tgt` and exact fallthrough `pos + 8`. -/
theorem a64_long_trampoline_pc_exact (pos tgt : Int)
    (h : fitsImm26 (tgt - (pos + 4)) = true) :
    (pos + 4) + decImm26Bytes (encImm26 (tgt - (pos + 4))) = tgt ∧
    pos + decImm19Bytes (encImm19 8) = pos + 8 := by
  refine ⟨?_, ?_⟩
  · rw [a64_imm26_roundtrip _ h]; omega
  · have h8 : fitsImm19 8 = true := by decide
    rw [a64_imm19_roundtrip 8 h8]
/--
info: 'ZedVerify.IcfShortBranchSound.a64_long_trampoline_pc_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.a64_long_trampoline_pc_exact

/-- Theorem 30: Exact AArch64 `imm19` boundaries (`±1 MiB`) and 4-byte alignment rejection. -/
theorem a64_imm19_exact_boundaries :
    fitsImm19 1048572 = true ∧ fitsImm19 1048576 = false ∧
    fitsImm19 (-1048576) = true ∧ fitsImm19 (-1048580) = false ∧
    fitsImm19 2 = false := by
  decide
/--
info: 'ZedVerify.IcfShortBranchSound.a64_imm19_exact_boundaries' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.IcfShortBranchSound.a64_imm19_exact_boundaries

end ZedVerify.IcfShortBranchSound
