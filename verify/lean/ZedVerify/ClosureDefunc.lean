/-
  ZedVerify.ClosureDefunc — Machine-checked Lean 4 soundness proofs for
  Whole-Module RVSDG Closure Defunctionalization & Tagged-Switch
  Devirtualization (`crates/zed-opt/src/closure_defunc/`):
  * Known-closure direct devirtualization (`direct_devirt_preserves_denotation`),
  * Closed-set (`2..=4` tags) tagged-switch `Gamma` devirtualization
    (`tagged_switch_devirt_preserves_denotation`),
  * Unboxed scalar capture SSA parameter passing & arity exactness
    (`unboxed_captures_exact`),
  * Dead pure factory & dead `NodeKind::Lambda` pruning soundness
    (`dead_factory_prune_sound`),
  * `@cryptosafe` isolation & fail-closed certificate verification
    (strictly decreasing indirect-call count, digest & target integrity,
    tag bounds, arity & non-export invariants),
  * Concrete positive witnesses and fail-closed tamper negative controls.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.ClosureDefunc

/-- Maximum tagged variants allowed in a certified defunctionalization switch. -/
def MAX_CERT_SWITCH_TAGS : Nat := 4

/-- Default maximum scalar captures unboxed per specialized lambda. -/
def DEFAULT_MAX_CAPTURES : Nat := 16

/-- Devirtualization mode mirroring `zed_opt::closure_defunc::DevirtMode`. -/
inductive DevirtMode where
  | direct
  | switch (k : Nat)
  deriving Repr, DecidableEq

/-- A closure value pairing an unboxed capture vector with its lambda body. -/
structure ClosureVal (k : Nat) where
  captures : Fin k → Int
  body : (Fin k → Int) → Int → Int

/-- Indirect application of a boxed closure value to an argument. -/
def evalIndirectApply {k : Nat} (cl : ClosureVal k) (arg : Int) : Int :=
  cl.body cl.captures arg

/-- Direct application of a specialized unboxed function receiving scalar
    captures directly as SSA parameters alongside `arg`. -/
def evalDirectSpec {k : Nat}
    (specBody : (Fin k → Int) → Int → Int) (caps : Fin k → Int) (arg : Int) : Int :=
  specBody caps arg

/-- Direct devirtualization preserves exact denotation for every capture vector
    and call argument whenever the specialized function clones the lambda body. -/
theorem direct_devirt_preserves_denotation {k : Nat}
    (cl : ClosureVal k) (specBody : (Fin k → Int) → Int → Int)
    (hclone : ∀ caps arg, specBody caps arg = cl.body caps arg) (arg : Int) :
    evalDirectSpec specBody cl.captures arg = evalIndirectApply cl arg := by
  unfold evalDirectSpec evalIndirectApply
  exact hclone cl.captures arg
/--
info: 'ZedVerify.ClosureDefunc.direct_devirt_preserves_denotation' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ClosureDefunc.direct_devirt_preserves_denotation

/-- A closed-set tagged closure table with `n` variants (`2 ≤ n ≤ 4`). -/
structure TaggedClosureTable (n k : Nat) where
  arm : Fin n → ClosureVal k

/-- Original `Gamma`-joined indirect call over a closed set of `n` closures. -/
def evalGammaIndirect {n k : Nat}
    (tbl : TaggedClosureTable n k) (tag : Fin n) (arg : Int) : Int :=
  evalIndirectApply (tbl.arm tag) arg

/-- Rewritten tagged-switch `Gamma` dispatching directly to specialized unboxed
    functions indexed by `tag`. -/
def evalTaggedSwitch {n k : Nat}
    (specs : Fin n → (Fin k → Int) → Int → Int)
    (capsOf : Fin n → Fin k → Int) (tag : Fin n) (arg : Int) : Int :=
  evalDirectSpec (specs tag) (capsOf tag) arg

/-- Tagged-switch devirtualization preserves exact denotation for every tag in
    a closed `Gamma` join when each arm matches its specialized unboxed callee. -/
theorem tagged_switch_devirt_preserves_denotation {n k : Nat}
    (tbl : TaggedClosureTable n k)
    (specs : Fin n → (Fin k → Int) → Int → Int)
    (capsOf : Fin n → Fin k → Int)
    (hbody : ∀ t caps arg, specs t caps arg = (tbl.arm t).body caps arg)
    (hcaps : ∀ t, capsOf t = (tbl.arm t).captures)
    (tag : Fin n) (arg : Int) :
    evalTaggedSwitch specs capsOf tag arg = evalGammaIndirect tbl tag arg := by
  unfold evalTaggedSwitch evalGammaIndirect evalDirectSpec evalIndirectApply
  rw [hcaps tag, hbody tag]
/--
info: 'ZedVerify.ClosureDefunc.tagged_switch_devirt_preserves_denotation' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ClosureDefunc.tagged_switch_devirt_preserves_denotation

/-- Unboxing a boxed closure environment into scalar SSA parameters appended to
    explicit parameters preserves every capture slot and exact arity `p + k`. -/
def unboxParamVec (params caps : List Int) : List Int :=
  params ++ caps

def readCaptureSlot (params caps : List Int) (i : Nat) : Option Int :=
  (unboxParamVec params caps)[params.length + i]?

theorem unboxed_captures_exact (params caps : List Int) (i : Nat) :
    (unboxParamVec params caps).length = params.length + caps.length ∧
    readCaptureSlot params caps i = caps[i]? := by
  refine ⟨List.length_append, ?_⟩
  unfold readCaptureSlot unboxParamVec
  rw [List.getElem?_append_right (by omega)]
  have hsub : params.length + i - params.length = i := by omega
  rw [hsub]
/--
info: 'ZedVerify.ClosureDefunc.unboxed_captures_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureDefunc.unboxed_captures_exact

/-- Pure closure-factory or `NodeKind::Lambda` allocation node in a region. -/
structure AllocNode where
  isPure : Bool
  useCount : Nat
  allocResult : Int
  deriving Repr, DecidableEq

/-- Region evaluation where an unused pure allocation does not affect output. -/
def evalWithAlloc (n : AllocNode) (cont : Option Int → Int) : Int :=
  if n.useCount == 0 then cont none else cont (some n.allocResult)

/-- Pruned region evaluation after eliminating a dead pure factory or lambda. -/
def evalPrunedAlloc (n : AllocNode) (cont : Option Int → Int) : Int :=
  if n.isPure && n.useCount == 0 then cont none else evalWithAlloc n cont

/-- Pruning a dead pure factory call or dead `NodeKind::Lambda` (`useCount = 0`)
    preserves exact region denotation. -/
theorem dead_factory_prune_sound (n : AllocNode) (cont : Option Int → Int) :
    evalPrunedAlloc n cont = evalWithAlloc n cont := by
  unfold evalPrunedAlloc evalWithAlloc
  cases hp : n.isPure <;> cases hu : (n.useCount == 0) <;> rfl
/--
info: 'ZedVerify.ClosureDefunc.dead_factory_prune_sound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ClosureDefunc.dead_factory_prune_sound

/-- Composing a sequence of devirtualized calls preserves end-to-end denotation. -/
def evalCallSeq {k : Nat} : List (ClosureVal k × Int) → Int
  | [] => 0
  | (cl, arg) :: rest => evalIndirectApply cl arg + evalCallSeq rest

def evalSpecSeq {k : Nat}
    (specs : List (((Fin k → Int) → Int → Int) × (Fin k → Int) × Int)) : Int :=
  match specs with
  | [] => 0
  | (fn, caps, arg) :: rest => evalDirectSpec fn caps arg + evalSpecSeq rest

theorem defunc_composition_preserves_denotation {k : Nat}
    (orig : List (ClosureVal k × Int))
    (rewritten : List (((Fin k → Int) → Int → Int) × (Fin k → Int) × Int))
    (hlen : orig.length = rewritten.length)
    (hmatch : ∀ (i : Nat) (h1 : i < orig.length) (h2 : i < rewritten.length),
      let (cl, arg) := orig[i]
      let (fn, caps, rarg) := rewritten[i]
      fn caps rarg = cl.body cl.captures arg) :
    evalSpecSeq rewritten = evalCallSeq orig := by
  induction orig generalizing rewritten with
  | nil =>
      cases rewritten with
      | nil => rfl
      | cons _ _ => cases hlen
  | cons hd tl ih =>
      cases rewritten with
      | nil => cases hlen
      | cons rhd rtl =>
          have h0 := hmatch 0 (by simp) (by simp)
          simp only [List.getElem_cons_zero] at h0
          have htail : evalSpecSeq rtl = evalCallSeq tl := by
            apply ih rtl (by simpa using hlen)
            intro i h1 h2
            have hi := hmatch (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
            simpa using hi
          simp only [evalSpecSeq, evalCallSeq, evalDirectSpec, evalIndirectApply, h0, htail]
/--
info: 'ZedVerify.ClosureDefunc.defunc_composition_preserves_denotation' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureDefunc.defunc_composition_preserves_denotation

/-! ### Fail-Closed Certificate Verification & `@cryptosafe` Isolation -/

/-- Entry in a framed closure defunctionalization certificate. -/
structure CertEntry where
  applyInCryptosafe : Bool
  mode : DevirtMode
  lambdaCount : Nat
  specCount : Nat
  capCountsLen : Nat
  anyLambdaInCryptosafe : Bool
  allCapsMatch : Bool
  anySpecExported : Bool
  allAritiesMatch : Bool
  deriving Repr, DecidableEq

/-- Abstract framed `ClosureDefuncCert` mirroring `closure_defunc/verify.rs`. -/
structure DefuncCert where
  beforeHash : Nat
  afterHash : Nat
  entries : List CertEntry
  certDigest : Nat
  deriving Repr, DecidableEq

/-- Observable module snapshot checked independently by the verifier. -/
structure ModulePairAudit where
  actualBeforeHash : Nat
  actualAfterHash : Nat
  cryptosafePreserved : Bool
  indirectBefore : Nat
  indirectAfter : Nat
  deriving Repr, DecidableEq

/-- Deterministic digest binding hashes and entry count (abstracting BLAKE3). -/
def computeDigest (beforeHash afterHash entryCount : Nat) : Nat :=
  beforeHash * 131 + afterHash * 37 + entryCount * 17 + 1

/-- Expected vector length for a `DevirtMode`, returning `none` outside `2..=4`. -/
def expectedModeLen : DevirtMode → Option Nat
  | .direct => some 1
  | .switch k => if 2 ≤ k && k ≤ MAX_CERT_SWITCH_TAGS then some k else none

/-- Verifies one `CertEntry` fail-closed. -/
def verifyEntry (e : CertEntry) : Bool :=
  if e.applyInCryptosafe || e.anyLambdaInCryptosafe || e.anySpecExported then
    false
  else
    match expectedModeLen e.mode with
    | none => false
    | some expected =>
        (e.lambdaCount == expected) &&
        (e.specCount == expected) &&
        (e.capCountsLen == expected) &&
        e.allCapsMatch &&
        e.allAritiesMatch

/-- Verifies all entries in a certificate fail-closed. -/
def verifyEntries : List CertEntry → Bool
  | [] => true
  | e :: rest => verifyEntry e && verifyEntries rest

/-- Independent fail-closed verifier mirroring `verify_closure_defunc_cert`. -/
def verifyCert (audit : ModulePairAudit) (cert : DefuncCert) : Bool :=
  (audit.actualBeforeHash == cert.beforeHash) &&
  (audit.actualAfterHash == cert.afterHash) &&
  (computeDigest cert.beforeHash cert.afterHash cert.entries.length == cert.certDigest) &&
  audit.cryptosafePreserved &&
  verifyEntries cert.entries &&
  (cert.entries.isEmpty || decide (audit.indirectAfter < audit.indirectBefore))

/-- `@cryptosafe` isolation: any violation of `cryptosafePreserved` or any entry
    targeting a `@cryptosafe` call-site or lambda is rejected fail-closed. -/
theorem closure_defunc_cryptosafe_isolation (audit : ModulePairAudit) (cert : DefuncCert)
    (e : CertEntry) :
    (audit.cryptosafePreserved = false → verifyCert audit cert = false) ∧
    (e.applyInCryptosafe = true → verifyEntry e = false) ∧
    (e.anyLambdaInCryptosafe = true → verifyEntry e = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [verifyCert, h]
  · intro h; simp [verifyEntry, h]
  · intro h; simp [verifyEntry, h]
/--
info: 'ZedVerify.ClosureDefunc.closure_defunc_cryptosafe_isolation' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureDefunc.closure_defunc_cryptosafe_isolation

/-- Any accepted non-empty certificate guarantees strictly fewer indirect calls. -/
theorem cert_requires_strict_indirect_reduction (audit : ModulePairAudit) (cert : DefuncCert)
    (hne : cert.entries.isEmpty = false) (hok : verifyCert audit cert = true) :
    audit.indirectAfter < audit.indirectBefore := by
  simp only [verifyCert, hne, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok.2
/--
info: 'ZedVerify.ClosureDefunc.cert_requires_strict_indirect_reduction' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureDefunc.cert_requires_strict_indirect_reduction

/-- Negative control: unreduced indirect-call count fails closed when entries
    are non-empty. -/
theorem cert_rejects_unreduced_indirect_count (audit : ModulePairAudit) (cert : DefuncCert)
    (hne : cert.entries.isEmpty = false)
    (hge : audit.indirectBefore ≤ audit.indirectAfter) :
    verifyCert audit cert = false := by
  have hnotlt : ¬ (audit.indirectAfter < audit.indirectBefore) := by omega
  simp [verifyCert, hne, hnotlt]
/--
info: 'ZedVerify.ClosureDefunc.cert_rejects_unreduced_indirect_count' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureDefunc.cert_rejects_unreduced_indirect_count

/-- Negative control: tampering `beforeHash`, `afterHash`, or `certDigest` fails
    closed. -/
theorem cert_rejects_digest_tamper (audit : ModulePairAudit) (cert : DefuncCert)
    (htamper : audit.actualBeforeHash ≠ cert.beforeHash ∨
               audit.actualAfterHash ≠ cert.afterHash ∨
               computeDigest cert.beforeHash cert.afterHash cert.entries.length ≠ cert.certDigest) :
    verifyCert audit cert = false := by
  have hne : ∀ a b : Nat, a ≠ b → (a == b) = false := by
    intro a b h
    cases heq : (a == b) with
    | false => rfl
    | true => exact False.elim (h (Nat.eq_of_beq_eq_true heq))
  rcases htamper with h1 | h2 | h3
  · simp [verifyCert, hne _ _ h1]
  · simp [verifyCert, hne _ _ h2]
  · simp [verifyCert, hne _ _ h3]
/--
info: 'ZedVerify.ClosureDefunc.cert_rejects_digest_tamper' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureDefunc.cert_rejects_digest_tamper

/-- Negative control: tagged-switch modes outside `2..=4` tags are rejected. -/
theorem cert_rejects_switch_tag_overflow (e : CertEntry) (k : Nat)
    (hmode : e.mode = .switch k) (hbad : k < 2 ∨ MAX_CERT_SWITCH_TAGS < k) :
    verifyEntry e = false := by
  have hnone : expectedModeLen (.switch k) = none := by
    unfold expectedModeLen MAX_CERT_SWITCH_TAGS at *
    have hcond : (decide (2 ≤ k) && decide (k ≤ 4)) = false := by
      rcases hbad with h1 | h2
      · have : decide (2 ≤ k) = false := decide_eq_false (by omega)
        simp [this]
      · have : decide (k ≤ 4) = false := decide_eq_false (by omega)
        simp [this]
    simp [hcond]
  unfold verifyEntry
  rw [hmode, hnone]
  cases e.applyInCryptosafe <;> cases e.anyLambdaInCryptosafe <;> cases e.anySpecExported <;> rfl
/--
info: 'ZedVerify.ClosureDefunc.cert_rejects_switch_tag_overflow' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureDefunc.cert_rejects_switch_tag_overflow

/-- Negative control: exported specialized functions or arity mismatches are
    rejected fail-closed. -/
theorem cert_rejects_exported_or_arity_mismatch (e : CertEntry)
    (hbad : e.anySpecExported = true ∨ e.allAritiesMatch = false ∨ e.allCapsMatch = false) :
    verifyEntry e = false := by
  rcases hbad with h1 | h2 | h3
  · simp [verifyEntry, h1]
  · unfold verifyEntry
    cases e.applyInCryptosafe <;> cases e.anyLambdaInCryptosafe <;> cases e.anySpecExported <;>
      cases expectedModeLen e.mode <;> simp [h2]
  · unfold verifyEntry
    cases e.applyInCryptosafe <;> cases e.anyLambdaInCryptosafe <;> cases e.anySpecExported <;>
      cases expectedModeLen e.mode <;> simp [h3]
/--
info: 'ZedVerify.ClosureDefunc.cert_rejects_exported_or_arity_mismatch' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ClosureDefunc.cert_rejects_exported_or_arity_mismatch

/-- Concrete positive witnesses and tamper negative controls. -/
def sampleDirectEntry : CertEntry :=
  ⟨false, .direct, 1, 1, 1, false, true, false, true⟩

def sampleSwitch3Entry : CertEntry :=
  ⟨false, .switch 3, 3, 3, 3, false, true, false, true⟩

def sampleBadSwitch5 : CertEntry :=
  ⟨false, .switch 5, 5, 5, 5, false, true, false, true⟩

def sampleAudit : ModulePairAudit :=
  ⟨101, 202, true, 4, 2⟩

def sampleValidCert : DefuncCert :=
  ⟨101, 202, [sampleDirectEntry, sampleSwitch3Entry], computeDigest 101 202 2⟩

def sampleTamperedCert : DefuncCert :=
  { sampleValidCert with certDigest := sampleValidCert.certDigest + 1 }

theorem cert_accepts_valid_direct_and_switch_witness :
    verifyCert sampleAudit sampleValidCert = true ∧
    verifyCert sampleAudit sampleTamperedCert = false ∧
    verifyEntry sampleBadSwitch5 = false ∧
    verifyCert { sampleAudit with indirectAfter := 4 } sampleValidCert = false := by
  refine ⟨by decide, by decide, by decide, by decide⟩
/--
info: 'ZedVerify.ClosureDefunc.cert_accepts_valid_direct_and_switch_witness' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ClosureDefunc.cert_accepts_valid_direct_and_switch_witness

end ZedVerify.ClosureDefunc
