/-
  Zero-Trust Lean 4 (`--trust=0`) Formal Proof:
  `Gamma` Hoist/Sink & `DemandedBits` Bit-Mask Narrowing Soundness
  (`crates/zed-opt/src/gamma_hoist_sink.rs`, `crates/zed-opt/src/demanded_bits*.rs`):
  (1) `Gamma` hoisting: common total-pure scalar expressions across every arm preserve
      exact evaluation semantics, never hoist fallible/div-by-zero/effectful/secret ops
      across untaken branches, and leave `@cryptosafe` regions untouched.
  (2) `Gamma` single-branch sinking: sinking a single-use, single-arm pure scalar
      computation preserves exact evaluation semantics across all arms and strictly
      reduces evaluated work on untaken arms while rejecting multi-use and `@cryptosafe`.
  (3) `DemandedBits` & `KnownBits` 64-bit two's-complement (`BitVec 64`) bit-mask
      narrowing, algebraic identities, low-bit addition masking, and backward
      demanded-bit propagation (`BitAnd`, `BitOr`, `BitXor`, `BitNot`, `Shl`, `Shr`).
-/
namespace ZedVerify.GammaHoistDemandedSound

/-! ## 1. `Gamma` Hoisting Soundness (`gamma_hoist_sink.rs`) -/

inductive PrimOp where
  | add | sub | mul | eq | ne
  | bitAnd | bitOr | bitXor
  | div | mod | shl | shr
  | effectful | secretOp
  deriving DecidableEq, Repr

structure Domain where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def inDomain (d : Domain) (v : BitVec 64) : Prop :=
  d.lo ≤ v.toInt ∧ v.toInt ≤ d.hi

def i64MinInt : Int := -(2 ^ 63)

def totalPure (op : PrimOp) (da db : Option Domain) : Bool :=
  match op with
  | .add | .sub | .mul | .eq | .ne | .bitAnd | .bitOr | .bitXor => true
  | .div =>
      match da, db with
      | some a, some b =>
          (b.lo > 0 || b.hi < 0) && (b.lo > -1 || b.hi < -1 || a.lo > i64MinInt)
      | none, some b =>
          (b.lo > 0 || b.hi < 0) && (b.lo > -1 || b.hi < -1)
      | _, none => false
  | .mod => match db with | some b => b.lo ≥ 1 | none => false
  | .shl | .shr => match db with | some b => b.lo ≥ 0 && b.hi ≤ 63 | none => false
  | .effectful | .secretOp => false

def isCommutative : PrimOp → Bool
  | .add | .mul | .eq | .ne | .bitAnd | .bitOr | .bitXor => true
  | _ => false

def evalPrim (op : PrimOp) (a b : BitVec 64) : Option (BitVec 64) :=
  match op with
  | .add => some (a + b)
  | .sub => some (a - b)
  | .mul => some (a * b)
  | .eq => some (if a == b then 1#64 else 0#64)
  | .ne => some (if a != b then 1#64 else 0#64)
  | .bitAnd => some (a &&& b)
  | .bitOr => some (a ||| b)
  | .bitXor => some (a ^^^ b)
  | .div =>
      if b.toInt == 0 || (a.toInt == i64MinInt && b.toInt == -1) then none
      else some (BitVec.sdiv a b)
  | .mod => if b.toInt ≤ 0 then none else some (BitVec.srem a b)
  | .shl => if 0 ≤ b.toInt && b.toInt ≤ 63 then some (a <<< b.toNat) else none
  | .shr => if 0 ≤ b.toInt && b.toInt ≤ 63 then some (BitVec.sshiftRight a b.toNat) else none
  | .effectful | .secretOp => none

theorem totalPure_never_traps (op : PrimOp) (da db : Option Domain) (a b : BitVec 64)
    (htp : totalPure op da db = true)
    (ha : ∀ d, da = some d → inDomain d a)
    (hb : ∀ d, db = some d → inDomain d b) :
    ∃ v, evalPrim op a b = some v := by
  cases op with
  | add | sub | mul | eq | ne | bitAnd | bitOr | bitXor => exact ⟨_, rfl⟩
  | effectful | secretOp => simp [totalPure] at htp
  | div =>
      cases db with
      | none => cases da <;> simp [totalPure] at htp
      | some dbv =>
          have hbv := hb dbv rfl; unfold inDomain at hbv
          cases da with
          | none =>
              simp only [totalPure, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at htp
              have hnz : b.toInt ≠ 0 := by omega
              have hnm1 : b.toInt ≠ -1 := by omega
              exact ⟨BitVec.sdiv a b, by simp [evalPrim, hnz, hnm1]⟩
          | some dav =>
              have hav := ha dav rfl; unfold inDomain at hav
              simp only [totalPure, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at htp
              have hnz : b.toInt ≠ 0 := by omega
              have hno : ¬(a.toInt = i64MinInt ∧ b.toInt = -1) := by omega
              refine ⟨BitVec.sdiv a b, ?_⟩
              simp only [evalPrim, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true]
              rw [ite_eq_right]; intro h; rcases h with h0 | h1; exact False.elim (hnz h0); exact False.elim (hno h1)
  | mod =>
      cases db with
      | none => simp [totalPure] at htp
      | some dbv =>
          have hbv := hb dbv rfl; unfold inDomain at hbv
          simp only [totalPure, decide_eq_true_eq] at htp
          have hpos : ¬(b.toInt ≤ 0) := by omega
          exact ⟨BitVec.srem a b, by simp [evalPrim, hpos]⟩
  | shl =>
      cases db with
      | none => simp [totalPure] at htp
      | some dbv =>
          have hbv := hb dbv rfl; unfold inDomain at hbv
          simp only [totalPure, Bool.and_eq_true, decide_eq_true_eq] at htp
          have hok : 0 ≤ b.toInt ∧ b.toInt ≤ 63 := by omega
          exact ⟨a <<< b.toNat, by simp [evalPrim, hok.1, hok.2]⟩
  | shr =>
      cases db with
      | none => simp [totalPure] at htp
      | some dbv =>
          have hbv := hb dbv rfl; unfold inDomain at hbv
          simp only [totalPure, Bool.and_eq_true, decide_eq_true_eq] at htp
          have hok : 0 ≤ b.toInt ∧ b.toInt ≤ 63 := by omega
          exact ⟨BitVec.sshiftRight a b.toNat, by simp [evalPrim, hok.1, hok.2]⟩
/-- info: 'ZedVerify.GammaHoistDemandedSound.totalPure_never_traps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.totalPure_never_traps

theorem hoist_rejects_fallible_effectful_secret :
    totalPure .div none none = false ∧
    totalPure .div (some ⟨i64MinInt, 10⟩) (some ⟨-1, 1⟩) = false ∧
    totalPure .mod none none = false ∧
    totalPure .shl none (some ⟨0, 64⟩) = false ∧
    totalPure .shr none (some ⟨-1, 32⟩) = false ∧
    totalPure .effectful none none = false ∧
    totalPure .secretOp none none = false := by
  decide
/-- info: 'ZedVerify.GammaHoistDemandedSound.hoist_rejects_fallible_effectful_secret' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.hoist_rejects_fallible_effectful_secret

theorem commutative_key_sound (op : PrimOp) (a b : BitVec 64)
    (hcomm : isCommutative op = true) :
    evalPrim op a b = evalPrim op b a := by
  cases op <;> simp [isCommutative] at hcomm
  · simp [evalPrim, BitVec.add_comm]
  · simp [evalPrim, BitVec.mul_comm]
  · by_cases h : a = b
    · subst h; rfl
    · have h' : b ≠ a := Ne.symm h; simp [evalPrim, h, h']
  · by_cases h : a = b
    · subst h; rfl
    · have h' : b ≠ a := Ne.symm h; simp [evalPrim, h, h']
  · simp [evalPrim, BitVec.and_comm]
  · simp [evalPrim, BitVec.or_comm]
  · simp [evalPrim, BitVec.xor_comm]
/-- info: 'ZedVerify.GammaHoistDemandedSound.commutative_key_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.commutative_key_sound

structure HoistArm (α : Type) where
  cryptoSafe : Bool
  prefixOp : PrimOp
  prefixDa : Option Domain
  prefixDb : Option Domain
  cont : BitVec 64 → Option α

def evalHoistArm {α : Type} (a b : BitVec 64) (arm : HoistArm α) : Option α :=
  match evalPrim arm.prefixOp a b with | none => none | some v => arm.cont v

def evalGammaOrig {α : Type} (a b : BitVec 64) (arms : List (HoistArm α)) (sel : Nat) : Option α :=
  match arms[sel]? with | none => none | some arm => evalHoistArm a b arm

def canHoistGamma {α : Type} (parentCrypto : Bool) (op : PrimOp)
    (da db : Option Domain) (arms : List (HoistArm α)) : Bool :=
  !parentCrypto && arms.length ≥ 2 && totalPure op da db &&
    arms.all (fun arm => !arm.cryptoSafe && arm.prefixOp == op)

def evalGammaHoisted {α : Type} (parentCrypto : Bool) (op : PrimOp)
    (da db : Option Domain) (a b : BitVec 64) (arms : List (HoistArm α)) (sel : Nat) : Option α :=
  if canHoistGamma parentCrypto op da db arms then
    match evalPrim op a b with
    | none => none
    | some hv => match arms[sel]? with | none => none | some arm => arm.cont hv
  else evalGammaOrig a b arms sel

theorem gamma_hoist_preserves_eval {α : Type} (parentCrypto : Bool) (op : PrimOp)
    (da db : Option Domain) (a b : BitVec 64) (arms : List (HoistArm α)) (sel : Nat)
    (ha : ∀ d, da = some d → inDomain d a)
    (hb : ∀ d, db = some d → inDomain d b) :
    evalGammaHoisted parentCrypto op da db a b arms sel = evalGammaOrig a b arms sel := by
  unfold evalGammaHoisted; split
  · rename_i hcan
    simp only [canHoistGamma, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hcan
    obtain ⟨v, hv⟩ := totalPure_never_traps op da db a b hcan.1.2 ha hb
    rw [hv]; unfold evalGammaOrig
    cases hget : arms[sel]? with
    | none => rfl
    | some arm =>
        have harm := hcan.2 arm (List.mem_of_getElem? hget)
        simp only [evalHoistArm, harm.2, hv]
  · rfl
/-- info: 'ZedVerify.GammaHoistDemandedSound.gamma_hoist_preserves_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.gamma_hoist_preserves_eval

theorem gamma_hoist_cryptosafe_untouched {α : Type} (parentCrypto : Bool) (op : PrimOp)
    (da db : Option Domain) (arms : List (HoistArm α))
    (hcs : parentCrypto = true ∨ ∃ arm ∈ arms, arm.cryptoSafe = true) :
    canHoistGamma parentCrypto op da db arms = false := by
  unfold canHoistGamma
  rcases hcs with hp | ⟨arm, hmem, hacs⟩
  · simp [hp]
  · simp only [Bool.and_eq_false_iff, List.all_eq_false]
    right; exact ⟨arm, hmem, by simp [hacs]⟩
/-- info: 'ZedVerify.GammaHoistDemandedSound.gamma_hoist_cryptosafe_untouched' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.gamma_hoist_cryptosafe_untouched

/-! ## 2. `Gamma` Single-Branch Sinking Soundness (`gamma_hoist_sink.rs`) -/

inductive BranchUse where | unused | single (idx : Nat) | multi deriving DecidableEq, Repr

def mergeBr (c : BranchUse) (b : Nat) : BranchUse :=
  match c with
  | .unused => .single b
  | .single k => if k == b then .single b else .multi
  | .multi => .multi

theorem mergeBr_idempotent (b : Nat) : mergeBr (.single b) b = .single b := by simp [mergeBr]
/-- info: 'ZedVerify.GammaHoistDemandedSound.mergeBr_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.mergeBr_idempotent

theorem mergeBr_distinct_is_multi (b1 b2 : Nat) (hne : b1 ≠ b2) :
    mergeBr (.single b1) b2 = .multi := by simp [mergeBr, hne]
/-- info: 'ZedVerify.GammaHoistDemandedSound.mergeBr_distinct_is_multi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.mergeBr_distinct_is_multi

theorem mergeBr_multi_absorbs (b : Nat) : mergeBr .multi b = .multi := rfl
/-- info: 'ZedVerify.GammaHoistDemandedSound.mergeBr_multi_absorbs' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.mergeBr_multi_absorbs

structure SinkArm (α : Type) where
  cryptoSafe : Bool
  usesPre : Bool
  body : Option (BitVec 64) → Option α
  bodyCost : Nat

def canSinkInto {α : Type} (parentCrypto : Bool) (op : PrimOp) (da db : Option Domain)
    (useCount : Nat) (target : BranchUse) (arms : List (SinkArm α)) : Option Nat :=
  match target with
  | .single t =>
      if !parentCrypto && arms.length ≥ 2 && useCount == 1 && totalPure op da db &&
          arms.all (fun a => !a.cryptoSafe) && t < arms.length then some t
      else none
  | _ => none

def evalPreSink {α : Type} (op : PrimOp) (a b : BitVec 64)
    (arms : List (SinkArm α)) (sel : Nat) : Option (α × Nat) :=
  match evalPrim op a b with
  | none => none
  | some v =>
      match arms[sel]? with
      | none => none
      | some arm =>
          match arm.body (if arm.usesPre then some v else none) with
          | none => none | some r => some (r, 1 + arm.bodyCost)

def evalPostSink {α : Type} (parentCrypto : Bool) (op : PrimOp) (da db : Option Domain)
    (useCount : Nat) (target : BranchUse) (a b : BitVec 64)
    (arms : List (SinkArm α)) (sel : Nat) : Option (α × Nat) :=
  match canSinkInto parentCrypto op da db useCount target arms with
  | none => evalPreSink op a b arms sel
  | some t =>
      match arms[sel]? with
      | none => none
      | some arm =>
          if sel == t then
            match evalPrim op a b with
            | none => none
            | some v =>
                match arm.body (if arm.usesPre then some v else none) with
                | none => none | some r => some (r, 1 + arm.bodyCost)
          else
            match arm.body none with
            | none => none | some r => some (r, arm.bodyCost)

theorem gamma_sink_preserves_eval_and_reduces_work {α : Type}
    (parentCrypto : Bool) (op : PrimOp) (da db : Option Domain)
    (useCount : Nat) (t : Nat) (a b : BitVec 64) (arms : List (SinkArm α)) (sel : Nat)
    (ha : ∀ d, da = some d → inDomain d a)
    (hb : ∀ d, db = some d → inDomain d b)
    (honly : ∀ i arm, arms[i]? = some arm → i ≠ t → arm.usesPre = false)
    (hcan : canSinkInto parentCrypto op da db useCount (.single t) arms = some t) :
    (evalPostSink parentCrypto op da db useCount (.single t) a b arms sel).map Prod.fst =
      (evalPreSink op a b arms sel).map Prod.fst ∧
    (∀ r1 c1 r2 c2,
      evalPreSink op a b arms sel = some (r1, c1) →
      evalPostSink parentCrypto op da db useCount (.single t) a b arms sel = some (r2, c2) →
      r2 = r1 ∧ (if sel = t then c2 = c1 else c2 < c1)) := by
  have htp : totalPure op da db = true := by
    dsimp only [canSinkInto] at hcan
    split at hcan
    · rename_i hc; simp only [Bool.and_eq_true] at hc; exact hc.1.1.2
    · cases hcan
  obtain ⟨v, hv⟩ := totalPure_never_traps op da db a b htp ha hb
  unfold evalPostSink evalPreSink; rw [hcan, hv]
  cases hget : arms[sel]? with
  | none => exact ⟨rfl, fun _ _ _ _ h1 => by cases h1⟩
  | some arm =>
      by_cases hst : sel = t
      · simp only [hst, beq_self_eq_true, ↓reduceIte]
        cases arm.body (if arm.usesPre then some v else none) with
        | none => exact ⟨trivial, fun _ _ _ _ h1 => by cases h1⟩
        | some r =>
            refine ⟨trivial, fun r1 c1 r2 c2 h1 h2 => ?_⟩
            cases h1; cases h2; exact ⟨rfl, rfl⟩
      · have hno : arm.usesPre = false := honly sel arm hget hst
        have hbeq : (sel == t) = false := beq_false_of_ne hst
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hno]
        cases arm.body none with
        | none => exact ⟨rfl, fun _ _ _ _ h1 => by cases h1⟩
        | some r =>
            refine ⟨rfl, fun r1 c1 r2 c2 h1 h2 => ?_⟩
            cases h1; cases h2; exact ⟨rfl, by simp [hst]⟩
/-- info: 'ZedVerify.GammaHoistDemandedSound.gamma_sink_preserves_eval_and_reduces_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.gamma_sink_preserves_eval_and_reduces_work

theorem gamma_sink_rejects_multi_use_and_cryptosafe {α : Type}
    (parentCrypto : Bool) (op : PrimOp) (da db : Option Domain)
    (useCount : Nat) (target : BranchUse) (arms : List (SinkArm α))
    (hbad : useCount ≠ 1 ∨ target = .multi ∨ parentCrypto = true ∨
      ∃ arm ∈ arms, arm.cryptoSafe = true) :
    canSinkInto parentCrypto op da db useCount target arms = none := by
  unfold canSinkInto
  cases target with
  | unused => rfl
  | multi => rfl
  | single t =>
      rcases hbad with huc | hmul | hp | ⟨arm, hmem, hcs⟩
      · simp [beq_false_of_ne huc]
      · cases hmul
      · simp [hp]
      · have hall : arms.all (fun a => !a.cryptoSafe) = false := by
          rw [List.all_eq_false]; exact ⟨arm, hmem, by simp [hcs]⟩
        simp [hall]
/-- info: 'ZedVerify.GammaHoistDemandedSound.gamma_sink_rejects_multi_use_and_cryptosafe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.gamma_sink_rejects_multi_use_and_cryptosafe

/-! ## 3. `DemandedBits` & `KnownBits` 64-Bit Bit-Mask Narrowing (`demanded_bits*.rs`) -/

abbrev BV64 := BitVec 64

structure KnownBits where
  zeros : BV64
  ones : BV64
  deriving DecidableEq, Repr

def KbSound (kb : KnownBits) (x : BV64) : Prop :=
  (kb.zeros &&& kb.ones = 0#64) ∧ (x &&& kb.zeros = 0#64) ∧ (x &&& kb.ones = kb.ones)

theorem and_mask_merge (x m1 m2 : BV64) : (x &&& m1) &&& m2 = x &&& (m1 &&& m2) := by
  apply BitVec.eq_of_getElem_eq; intro i hi; simp [Bool.and_assoc]
/-- info: 'ZedVerify.GammaHoistDemandedSound.and_mask_merge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.and_mask_merge

theorem or_mask_merge (x m1 m2 : BV64) : (x ||| m1) ||| m2 = x ||| (m1 ||| m2) := by
  apply BitVec.eq_of_getElem_eq; intro i hi; simp [Bool.or_assoc]
/-- info: 'ZedVerify.GammaHoistDemandedSound.or_mask_merge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.or_mask_merge

theorem xor_self_zero (x : BV64) : x ^^^ x = 0#64 := by
  apply BitVec.eq_of_getElem_eq; intro i hi; simp
/-- info: 'ZedVerify.GammaHoistDemandedSound.xor_self_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.xor_self_zero

theorem not_not_cancel (x : BV64) : ~~~(~~~x) = x := by
  apply BitVec.eq_of_getElem_eq; intro i hi; simp
/-- info: 'ZedVerify.GammaHoistDemandedSound.not_not_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.not_not_cancel

def lowMask (k : Nat) : BV64 := BitVec.ofNat 64 (2 ^ k - 1)

theorem add_lowMask_narrow (a b : BV64) (k : Nat) (hk : k ≤ 64) :
    ((a + b) &&& lowMask k) = (((a &&& lowMask k) + (b &&& lowMask k)) &&& lowMask k) := by
  have hlt : 2 ^ k - 1 < 2 ^ 64 := by
    have hpow : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega
  have hmod : ∀ x : BV64, (x &&& lowMask k).toNat = x.toNat % 2 ^ k := by
    intro x
    rw [BitVec.toNat_and, lowMask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
      Nat.and_two_pow_sub_one_eq_mod]
  apply BitVec.eq_of_toNat_eq
  rw [hmod, hmod, BitVec.toNat_add, BitVec.toNat_add, hmod, hmod]
  have hdvd : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hk
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod]
/-- info: 'ZedVerify.GammaHoistDemandedSound.add_lowMask_narrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.add_lowMask_narrow

theorem add_noncontiguous_mask_counterexample :
    ((1#64 + 1#64) &&& 2#64) ≠ (((1#64 &&& 2#64) + (1#64 &&& 2#64)) &&& 2#64) := by decide
/-- info: 'ZedVerify.GammaHoistDemandedSound.add_noncontiguous_mask_counterexample' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.add_noncontiguous_mask_counterexample

theorem merge_nested_shl (x : BV64) (c1 c2 : Nat) (_h : c1 + c2 ≤ 63) :
    (x <<< c1) <<< c2 = x <<< (c1 + c2) := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp only [BitVec.getElem_shiftLeft]
  by_cases h2 : i < c2
  · have h12 : i < c1 + c2 := by omega
    simp [h2, h12]
  · by_cases h1 : i - c2 < c1
    · have h12 : i < c1 + c2 := by omega
      simp [h2, h1, h12]
    · have h12 : ¬(i < c1 + c2) := by omega
      have hsub : i - c2 - c1 = i - (c1 + c2) := by omega
      simp [h2, h1, h12, hsub]
/-- info: 'ZedVerify.GammaHoistDemandedSound.merge_nested_shl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.merge_nested_shl

theorem merge_nested_ashr (x : BV64) (c1 c2 : Nat) (_h : c1 + c2 ≤ 63) :
    BitVec.sshiftRight (BitVec.sshiftRight x c1) c2 = BitVec.sshiftRight x (c1 + c2) := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp only [BitVec.getElem_sshiftRight]
  by_cases h1 : c2 + i < 64
  · have h2 : c1 + (c2 + i) = c1 + c2 + i := by omega
    by_cases h3 : c1 + c2 + i < 64
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
  · have h3 : ¬(c1 + c2 + i < 64) := by omega
    simp [h1, h3, BitVec.msb_sshiftRight]
/-- info: 'ZedVerify.GammaHoistDemandedSound.merge_nested_ashr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.merge_nested_ashr

theorem kb_exact_sound (kb : KnownBits) (x : BV64) (h : KbSound kb x)
    (hex : kb.zeros ||| kb.ones = BitVec.allOnes 64) : x = kb.ones := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  have hall := congrArg (fun v => v[i]) hex
  have hz := congrArg (fun v => v[i]) h.2.1
  have ho := congrArg (fun v => v[i]) h.2.2
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_allOnes, BitVec.getElem_zero] at hall hz ho
  revert hall hz ho; cases x[i] <;> cases kb.zeros[i] <;> cases kb.ones[i] <;> decide
/-- info: 'ZedVerify.GammaHoistDemandedSound.kb_exact_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.kb_exact_sound

theorem kb_bitNot_sound (ka : KnownBits) (a : BV64) (ha : KbSound ka a) :
    KbSound ⟨ka.ones, ka.zeros⟩ (~~~a) := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getElem_eq; intro i hi
    have h1 := congrArg (fun v => v[i]) ha.1
    have h2 := congrArg (fun v => v[i]) ha.2.1
    have h3 := congrArg (fun v => v[i]) ha.2.2
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at h1 h2 h3 ⊢
    revert h1 h2 h3; cases a[i] <;> cases ka.zeros[i] <;> cases ka.ones[i] <;> decide)
/-- info: 'ZedVerify.GammaHoistDemandedSound.kb_bitNot_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.kb_bitNot_sound

theorem kb_bitAnd_sound (ka kb : KnownBits) (a b : BV64)
    (ha : KbSound ka a) (hb : KbSound kb b) :
    KbSound ⟨ka.zeros ||| kb.zeros, ka.ones &&& kb.ones⟩ (a &&& b) := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getElem_eq; intro i hi
    have h1 := congrArg (fun v => v[i]) ha.1; have h2 := congrArg (fun v => v[i]) hb.1
    have h3 := congrArg (fun v => v[i]) ha.2.1; have h4 := congrArg (fun v => v[i]) hb.2.1
    have h5 := congrArg (fun v => v[i]) ha.2.2; have h6 := congrArg (fun v => v[i]) hb.2.2
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at h1 h2 h3 h4 h5 h6 ⊢
    revert h1 h2 h3 h4 h5 h6
    cases a[i] <;> cases b[i] <;> cases ka.zeros[i] <;> cases ka.ones[i] <;>
      cases kb.zeros[i] <;> cases kb.ones[i] <;> decide)
/-- info: 'ZedVerify.GammaHoistDemandedSound.kb_bitAnd_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.kb_bitAnd_sound

theorem kb_bitOr_sound (ka kb : KnownBits) (a b : BV64)
    (ha : KbSound ka a) (hb : KbSound kb b) :
    KbSound ⟨ka.zeros &&& kb.zeros, ka.ones ||| kb.ones⟩ (a ||| b) := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getElem_eq; intro i hi
    have h1 := congrArg (fun v => v[i]) ha.1; have h2 := congrArg (fun v => v[i]) hb.1
    have h3 := congrArg (fun v => v[i]) ha.2.1; have h4 := congrArg (fun v => v[i]) hb.2.1
    have h5 := congrArg (fun v => v[i]) ha.2.2; have h6 := congrArg (fun v => v[i]) hb.2.2
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at h1 h2 h3 h4 h5 h6 ⊢
    revert h1 h2 h3 h4 h5 h6
    cases a[i] <;> cases b[i] <;> cases ka.zeros[i] <;> cases ka.ones[i] <;>
      cases kb.zeros[i] <;> cases kb.ones[i] <;> decide)
/-- info: 'ZedVerify.GammaHoistDemandedSound.kb_bitOr_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.kb_bitOr_sound

theorem kb_bitXor_sound (ka kb : KnownBits) (a b : BV64)
    (ha : KbSound ka a) (hb : KbSound kb b) :
    KbSound ⟨(ka.zeros &&& kb.zeros) ||| (ka.ones &&& kb.ones),
             (ka.zeros &&& kb.ones) ||| (ka.ones &&& kb.zeros)⟩ (a ^^^ b) := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getElem_eq; intro i hi
    have h1 := congrArg (fun v => v[i]) ha.1; have h2 := congrArg (fun v => v[i]) hb.1
    have h3 := congrArg (fun v => v[i]) ha.2.1; have h4 := congrArg (fun v => v[i]) hb.2.1
    have h5 := congrArg (fun v => v[i]) ha.2.2; have h6 := congrArg (fun v => v[i]) hb.2.2
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_zero] at h1 h2 h3 h4 h5 h6 ⊢
    revert h1 h2 h3 h4 h5 h6
    cases a[i] <;> cases b[i] <;> cases ka.zeros[i] <;> cases ka.ones[i] <;>
      cases kb.zeros[i] <;> cases kb.ones[i] <;> decide)
/-- info: 'ZedVerify.GammaHoistDemandedSound.kb_bitXor_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.kb_bitXor_sound

theorem demanded_bypass_and_sound (ka kb : KnownBits) (a b dem : BV64)
    (ha : KbSound ka a) (hb : KbSound kb b)
    (hcond : dem &&& ~~~ka.zeros &&& ~~~kb.ones = 0#64) :
    (a &&& b) &&& dem = a &&& dem := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  have hc := congrArg (fun v => v[i]) hcond
  have haz := congrArg (fun v => v[i]) ha.2.1
  have hbo := congrArg (fun v => v[i]) hb.2.2
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at hc haz hbo ⊢
  revert hc haz hbo
  cases dem[i] <;> cases a[i] <;> cases b[i] <;> cases ka.zeros[i] <;> cases kb.ones[i] <;> decide
/-- info: 'ZedVerify.GammaHoistDemandedSound.demanded_bypass_and_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.demanded_bypass_and_sound

theorem demanded_bypass_or_sound (ka kb : KnownBits) (a b dem : BV64)
    (ha : KbSound ka a) (hb : KbSound kb b)
    (hcond : dem &&& ~~~ka.ones &&& ~~~kb.zeros = 0#64) :
    (a ||| b) &&& dem = a &&& dem := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  have hc := congrArg (fun v => v[i]) hcond
  have hao := congrArg (fun v => v[i]) ha.2.2
  have hbz := congrArg (fun v => v[i]) hb.2.1
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero] at hc hao hbz ⊢
  revert hc hao hbz
  cases dem[i] <;> cases a[i] <;> cases b[i] <;> cases ka.ones[i] <;> cases kb.zeros[i] <;> decide
/-- info: 'ZedVerify.GammaHoistDemandedSound.demanded_bypass_or_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.demanded_bypass_or_sound

theorem demanded_bypass_xor_sound (kb : KnownBits) (a b dem : BV64)
    (hb : KbSound kb b) (hcond : dem &&& ~~~kb.zeros = 0#64) :
    (a ^^^ b) &&& dem = a &&& dem := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  have hc := congrArg (fun v => v[i]) hcond
  have hbz := congrArg (fun v => v[i]) hb.2.1
  simp only [BitVec.getElem_and, BitVec.getElem_xor, BitVec.getElem_not, BitVec.getElem_zero] at hc hbz ⊢
  revert hc hbz
  cases dem[i] <;> cases a[i] <;> cases b[i] <;> cases kb.zeros[i] <;> decide
/-- info: 'ZedVerify.GammaHoistDemandedSound.demanded_bypass_xor_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.demanded_bypass_xor_sound

theorem prop_demanded_and_sound (kb : KnownBits) (a a' b dem : BV64)
    (hb : KbSound kb b)
    (heq : a &&& (dem &&& ~~~kb.zeros) = a' &&& (dem &&& ~~~kb.zeros)) :
    (a &&& b) &&& dem = (a' &&& b) &&& dem := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  have h1 := congrArg (fun v => v[i]) heq
  have hbz := congrArg (fun v => v[i]) hb.2.1
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at h1 hbz ⊢
  revert h1 hbz
  cases dem[i] <;> cases a[i] <;> cases a'[i] <;> cases b[i] <;> cases kb.zeros[i] <;> decide
/-- info: 'ZedVerify.GammaHoistDemandedSound.prop_demanded_and_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.prop_demanded_and_sound

theorem prop_demanded_or_sound (kb : KnownBits) (a a' b dem : BV64)
    (hb : KbSound kb b)
    (heq : a &&& (dem &&& ~~~kb.ones) = a' &&& (dem &&& ~~~kb.ones)) :
    (a ||| b) &&& dem = (a' ||| b) &&& dem := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  have h1 := congrArg (fun v => v[i]) heq
  have hbo := congrArg (fun v => v[i]) hb.2.2
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not] at h1 hbo ⊢
  revert h1 hbo
  cases dem[i] <;> cases a[i] <;> cases a'[i] <;> cases b[i] <;> cases kb.ones[i] <;> decide
/-- info: 'ZedVerify.GammaHoistDemandedSound.prop_demanded_or_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.prop_demanded_or_sound

theorem prop_demanded_xor_sound (a a' b dem : BV64) (heq : a &&& dem = a' &&& dem) :
    (a ^^^ b) &&& dem = (a' ^^^ b) &&& dem := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  have h1 := congrArg (fun v => v[i]) heq
  simp only [BitVec.getElem_and, BitVec.getElem_xor] at h1 ⊢
  revert h1; cases dem[i] <;> cases a[i] <;> cases a'[i] <;> cases b[i] <;> decide
/-- info: 'ZedVerify.GammaHoistDemandedSound.prop_demanded_xor_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.prop_demanded_xor_sound

theorem prop_demanded_shl_sound (a a' dem : BV64) (k : Nat) (_hk : k < 64)
    (heq : a &&& (dem >>> k) = a' &&& (dem >>> k)) :
    (a <<< k) &&& dem = (a' <<< k) &&& dem := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft]
  by_cases hlt : i < k
  · simp [hlt]
  · have hsub : i - k < 64 := by omega
    have h1 := congrArg (fun v => v[i - k]) heq
    simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight] at h1
    have hadd : k + (i - k) = i := by omega
    rw [hadd, BitVec.getLsbD_eq_getElem hi] at h1
    simp [hlt, h1]
/-- info: 'ZedVerify.GammaHoistDemandedSound.prop_demanded_shl_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.prop_demanded_shl_sound

def demandedAshrMask (dem : BV64) (k : Nat) : BV64 :=
  (dem <<< k) |||
    if k != 0 && (dem &&& ~~~(BitVec.allOnes 64 >>> k)) != 0#64 then (1#64 <<< 63) else 0#64

theorem prop_demanded_ashr_sound (a a' dem : BV64) (k : Nat) (_hk : k < 64)
    (heq : a &&& demandedAshrMask dem k = a' &&& demandedAshrMask dem k) :
    (BitVec.sshiftRight a k) &&& dem = (BitVec.sshiftRight a' k) &&& dem := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_sshiftRight]
  cases hdi : dem[i] with
  | false => simp
  | true =>
      simp only [Bool.and_true]
      by_cases hki : k + i < 64
      · have h1 := congrArg (fun v => v[k + i]) heq
        simp only [demandedAshrMask, BitVec.getElem_and, BitVec.getElem_or,
          BitVec.getElem_shiftLeft] at h1
        have hge : ¬(k + i < k) := by omega
        have hsub : k + i - k = i := by omega
        simp only [hge, decide_false, Bool.not_false, hsub, hdi, Bool.true_or, Bool.and_true] at h1
        simp [hki, h1]
      · have hkpos : k ≠ 0 := by omega
        have hnz : (dem &&& ~~~(BitVec.allOnes 64 >>> k)) ≠ 0#64 := by
          intro h0
          have hb := congrArg (fun v => v[i]) h0
          simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_ushiftRight,
            BitVec.getElem_zero, hdi, BitVec.getLsbD_allOnes, hki, decide_false,
            Bool.not_false, Bool.and_true] at hb
          exact Bool.noConfusion hb
        have hcond : (k != 0 && (dem &&& ~~~(BitVec.allOnes 64 >>> k)) != 0#64) = true :=
          Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr hkpos, bne_iff_ne.mpr hnz⟩
        have h1 := congrArg (fun v => v[63]) heq
        simp only [demandedAshrMask, hcond, ↓reduceIte, BitVec.getElem_and, BitVec.getElem_or] at h1
        have hbit63 : (1#64 <<< 63)[63]'(by decide) = true := by decide
        rw [hbit63, Bool.or_true, Bool.and_true, Bool.and_true] at h1
        simp only [hki, ↓reduceDIte, BitVec.msb_eq_getLsbD_last]
        rw [BitVec.getLsbD_eq_getElem (by decide : 63 < 64),
            BitVec.getLsbD_eq_getElem (by decide : 63 < 64)]
        exact h1
/-- info: 'ZedVerify.GammaHoistDemandedSound.prop_demanded_ashr_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GammaHoistDemandedSound.prop_demanded_ashr_sound

end ZedVerify.GammaHoistDemandedSound
