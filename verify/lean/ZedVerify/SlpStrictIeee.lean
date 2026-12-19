/-
  Zero-Trust Lean 4 Proofs (`--trust=0 -DwarningAsError=true`):
  (1) Strict-IEEE Horizontal SLP Vectorization (`2/4/8`-wide SIMD lanes,
      `fadd`/`fsub`/`fmul`/`fdiv`, zero FMA contraction without `@approx`)
  (2) Boundary-Only IEEE-754 NaN Canonicalization (`toBits`, `totalOrder`,
      `hash`, `min`/`max`) observational indistinguishability vs eager per-op
  (3) Fail-Closed `#secret`-Tainted Gather & `@cryptosafe` Rejection
  Mirrors `crates/zed-opt/src/slp_vec/` (`analyze.rs`, `iso.rs`, `mem.rs`).
-/
namespace ZedVerify.SlpStrictIeee

/-! ## 0. IEEE-754 Binary64 Bit Model & Canonical NaN -/
def canonNanBits : Nat := 0x7ff8000000000000
def expMask : Nat := 0x7ff0000000000000
def fracMask : Nat := 0x000fffffffffffff
def signMask : Nat := 0x8000000000000000
def word64Mask : Nat := 0xffffffffffffffff

def isNanBits (w : Nat) : Bool :=
  (w &&& expMask) == expMask && (w &&& fracMask) != 0

def canonNan (w : Nat) : Nat :=
  if isNanBits w then canonNanBits else w

def totalOrderKey (w : Nat) : Nat :=
  let w64 := w &&& word64Mask
  if (w64 &&& signMask) != 0 then w64 ^^^ word64Mask else w64 ^^^ signMask

/-- Theorem 1: `canonNanBits` is itself a valid binary64 NaN. -/
theorem canon_nan_is_nan : isNanBits canonNanBits = true := by decide
/-- info: 'ZedVerify.SlpStrictIeee.canon_nan_is_nan' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.canon_nan_is_nan

/-- Theorem 2: `canonNan` maps every NaN word to `canonNanBits`. -/
theorem canon_nan_on_nan (w : Nat) (h : isNanBits w = true) : canonNan w = canonNanBits := by
  simp [canonNan, h]
/-- info: 'ZedVerify.SlpStrictIeee.canon_nan_on_nan' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.canon_nan_on_nan

/-- Theorem 3: `canonNan` leaves non-NaN words bit-for-bit unchanged. -/
theorem canon_nan_non_nan (w : Nat) (h : isNanBits w = false) : canonNan w = w := by
  simp [canonNan, h]
/-- info: 'ZedVerify.SlpStrictIeee.canon_nan_non_nan' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.canon_nan_non_nan

/-- Theorem 4: `canonNan` preserves the `isNanBits` predicate. -/
theorem canon_nan_preserves_is_nan (w : Nat) : isNanBits (canonNan w) = isNanBits w := by
  unfold canonNan
  by_cases h : isNanBits w = true
  · simp [h, canon_nan_is_nan]
  · simp [h]
/-- info: 'ZedVerify.SlpStrictIeee.canon_nan_preserves_is_nan' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.canon_nan_preserves_is_nan

/-- Theorem 5: `canonNan` is idempotent. -/
theorem canon_nan_idempotent (w : Nat) : canonNan (canonNan w) = canonNan w := by
  unfold canonNan
  by_cases h : isNanBits w = true
  · simp [h, canon_nan_is_nan]
  · simp [h]
/-- info: 'ZedVerify.SlpStrictIeee.canon_nan_idempotent' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.canon_nan_idempotent

/-! ## 1. Strict-IEEE Horizontal SLP Vectorization (`2/4/8`-wide, No FMA without `@approx`) -/
inductive SlpWidth where | w2 | w4 | w8 deriving Repr, DecidableEq

def SlpWidth.lanes : SlpWidth → Nat
  | .w2 => 2 | .w4 => 4 | .w8 => 8

inductive SlpFpOp where | fadd | fsub | fmul | fdiv deriving Repr, DecidableEq
inductive FpMode where | strict | approx deriving Repr, DecidableEq

def allowFmaContraction : FpMode → Bool
  | .strict => false | .approx => true

structure IeeeSemantics where
  evalOp : SlpFpOp → Nat → Nat → Nat
  evalFma : Nat → Nat → Nat → Nat
  nanPropLeft : ∀ op a b, isNanBits a = true → isNanBits (evalOp op a b) = true
  nanPropRight : ∀ op a b, isNanBits b = true → isNanBits (evalOp op a b) = true

structure ScalarNode where
  dst : Nat
  op : SlpFpOp
  lhs : Nat
  rhs : Nat
  deriving Repr, DecidableEq

def envSet (env : Nat → Nat) (k v : Nat) : Nat → Nat :=
  fun x => if x == k then v else env x

def execScalarList (sem : IeeeSemantics) (env : Nat → Nat) : List ScalarNode → (Nat → Nat)
  | [] => env
  | n :: ns =>
      let res := sem.evalOp n.op (env n.lhs) (env n.rhs)
      execScalarList sem (envSet env n.dst res) ns

def execSimdPackAux (sem : IeeeSemantics) (op : SlpFpOp) (baseEnv curEnv : Nat → Nat) :
    List ScalarNode → (Nat → Nat)
  | [] => curEnv
  | n :: ns =>
      let res := sem.evalOp op (baseEnv n.lhs) (baseEnv n.rhs)
      execSimdPackAux sem op baseEnv (envSet curEnv n.dst res) ns

def execSimdPack (sem : IeeeSemantics) (op : SlpFpOp) (env : Nat → Nat)
    (nodes : List ScalarNode) : Nat → Nat :=
  execSimdPackAux sem op env env nodes

def allSameOp (op : SlpFpOp) (nodes : List ScalarNode) : Prop :=
  ∀ n, n ∈ nodes → n.op = op

def lanesIndependent (nodes : List ScalarNode) : Prop :=
  ∀ n1, n1 ∈ nodes → ∀ n2, n2 ∈ nodes → n1.lhs ≠ n2.dst ∧ n1.rhs ≠ n2.dst

/-- Theorem 6: `execSimdPackAux` equals `execScalarList` when environments agree on inputs. -/
theorem execSimdPackAux_eq_execScalarList (sem : IeeeSemantics) (op : SlpFpOp)
    (baseEnv curEnv : Nat → Nat) (ns : List ScalarNode)
    (hOp : allSameOp op ns) (hInd : lanesIndependent ns)
    (hAgree : ∀ n, n ∈ ns → curEnv n.lhs = baseEnv n.lhs ∧ curEnv n.rhs = baseEnv n.rhs) :
    ∀ x, execSimdPackAux sem op baseEnv curEnv ns x = execScalarList sem curEnv ns x := by
  induction ns generalizing curEnv with
  | nil => intro x; rfl
  | cons n rest ih =>
      intro x
      simp only [execSimdPackAux, execScalarList]
      have hNOp : n.op = op := hOp n (List.mem_cons_self ..)
      have hNAgree := hAgree n (List.mem_cons_self ..)
      rw [hNOp, hNAgree.1, hNAgree.2]
      apply ih
      · intro m hm; exact hOp m (List.mem_cons_of_mem n hm)
      · intro m1 hm1 m2 hm2
        exact hInd m1 (List.mem_cons_of_mem n hm1) m2 (List.mem_cons_of_mem n hm2)
      · intro m hm
        have hNe := hInd m (List.mem_cons_of_mem n hm) n (List.mem_cons_self ..)
        have hAgM := hAgree m (List.mem_cons_of_mem n hm)
        have hL : (m.lhs == n.dst) = false := beq_false_of_ne hNe.1
        have hR : (m.rhs == n.dst) = false := beq_false_of_ne hNe.2
        simp [envSet, hL, hR, hAgM.1, hAgM.2]
/-- info: 'ZedVerify.SlpStrictIeee.execSimdPackAux_eq_execScalarList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.execSimdPackAux_eq_execScalarList

/-- Theorem 7 (Master SLP Pack Soundness): Independent scalar ops match SIMD packing bit-for-bit. -/
theorem slp_pack_bit_exact (sem : IeeeSemantics) (op : SlpFpOp) (env : Nat → Nat)
    (nodes : List ScalarNode)
    (hOp : allSameOp op nodes) (hInd : lanesIndependent nodes) :
    ∀ x, execSimdPack sem op env nodes x = execScalarList sem env nodes x :=
  execSimdPackAux_eq_execScalarList sem op env env nodes hOp hInd (fun _ _ => ⟨rfl, rfl⟩)
/-- info: 'ZedVerify.SlpStrictIeee.slp_pack_bit_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.slp_pack_bit_exact

def evalSimdVec (sem : IeeeSemantics) (w : SlpWidth) (op : SlpFpOp)
    (lhs rhs : Fin w.lanes → Nat) : Fin w.lanes → Nat :=
  fun i => sem.evalOp op (lhs i) (rhs i)

/-- Theorem 8: Lane extraction from `2/4/8`-wide SIMD vectors preserves exact scalar bits. -/
theorem slp_width_lane_exact (sem : IeeeSemantics) (w : SlpWidth) (op : SlpFpOp)
    (lhs rhs : Fin w.lanes → Nat) (i : Fin w.lanes) :
    evalSimdVec sem w op lhs rhs i = sem.evalOp op (lhs i) (rhs i) := rfl
/-- info: 'ZedVerify.SlpStrictIeee.slp_width_lane_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.slp_width_lane_exact

/-- Theorem 9: Concrete `2`-wide, `4`-wide, and `8`-wide pack widths equal `2`, `4`, `8`. -/
theorem slp_widths_2_4_8 :
    SlpWidth.w2.lanes = 2 ∧ SlpWidth.w4.lanes = 4 ∧ SlpWidth.w8.lanes = 8 := ⟨rfl, rfl, rfl⟩
/-- info: 'ZedVerify.SlpStrictIeee.slp_widths_2_4_8' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.slp_widths_2_4_8

def evalMulAdd (sem : IeeeSemantics) (mode : FpMode) (a b c : Nat) : Nat :=
  if allowFmaContraction mode then sem.evalFma a b c
  else sem.evalOp .fadd (sem.evalOp .fmul a b) c

/-- Theorem 10 (No FMA without `@approx`): `FpMode.strict` executes separate `fmul` then `fadd`. -/
theorem strict_forbids_fma_contraction (sem : IeeeSemantics) (a b c : Nat) :
    allowFmaContraction .strict = false ∧
      evalMulAdd sem .strict a b c = sem.evalOp .fadd (sem.evalOp .fmul a b) c := ⟨rfl, rfl⟩
/-- info: 'ZedVerify.SlpStrictIeee.strict_forbids_fma_contraction' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.strict_forbids_fma_contraction

/-- Theorem 11 (2-Stage Packed Mul+Add): Packed `fmul`->`fadd` matches scalar strict semantics. -/
theorem slp_two_stage_mul_add_strict_exact (sem : IeeeSemantics) (w : SlpWidth)
    (a b c : Fin w.lanes → Nat) (i : Fin w.lanes) :
    evalSimdVec sem w .fadd (evalSimdVec sem w .fmul a b) c i =
      evalMulAdd sem .strict (a i) (b i) (c i) := rfl
/-- info: 'ZedVerify.SlpStrictIeee.slp_two_stage_mul_add_strict_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.slp_two_stage_mul_add_strict_exact

def witnessSem : IeeeSemantics where
  evalOp
    | .fadd, a, b => if isNanBits a || isNanBits b then canonNanBits else (a + b) / 2
    | .fsub, a, b => if isNanBits a || isNanBits b then canonNanBits else a - b
    | .fmul, a, b => if isNanBits a || isNanBits b then canonNanBits else (a * b) / 2
    | .fdiv, a, b => if isNanBits a || isNanBits b then canonNanBits else a / (b + 1)
  evalFma a b c :=
    if isNanBits a || isNanBits b || isNanBits c then canonNanBits else (a * b + c) / 2
  nanPropLeft := by
    intro op a b ha
    cases op <;> simp only [ha, Bool.true_or, ↓reduceIte] <;> exact canon_nan_is_nan
  nanPropRight := by
    intro op a b hb
    cases op <;> simp only [hb, Bool.or_true, ↓reduceIte] <;> exact canon_nan_is_nan

/-- Theorem 12 (Negative Control): FMA contraction under `@approx` diverges from `strict`. -/
theorem neg_fma_contraction_diverges_from_strict :
    evalMulAdd witnessSem .approx 3 3 2 ≠ evalMulAdd witnessSem .strict 3 3 2 := by decide
/-- info: 'ZedVerify.SlpStrictIeee.neg_fma_contraction_diverges_from_strict' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.neg_fma_contraction_diverges_from_strict

/-- Theorem 13 (Negative Control): Dependent lanes diverge under simultaneous SIMD packing. -/
theorem neg_dependent_lanes_diverge :
    let env : Nat → Nat := fun v => if v == 0 then 10 else if v == 1 then 4 else 0
    let nodes : List ScalarNode := [
      { dst := 2, op := .fadd, lhs := 0, rhs := 1 },
      { dst := 3, op := .fadd, lhs := 2, rhs := 1 }
    ]
    execSimdPack witnessSem .fadd env nodes 3 ≠ execScalarList witnessSem env nodes 3 := by decide
/-- info: 'ZedVerify.SlpStrictIeee.neg_dependent_lanes_diverge' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.neg_dependent_lanes_diverge

/-! ## 2. Boundary-Only IEEE-754 NaN Canonicalization -/

/-- Theorem 14 (Single-Op Sinking): Sinking `canonNan` past any strict-IEEE op is bit-exact. -/
theorem sink_canon_across_op (sem : IeeeSemantics) (op : SlpFpOp) (a b : Nat) :
    canonNan (sem.evalOp op (canonNan a) (canonNan b)) = canonNan (sem.evalOp op a b) := by
  by_cases ha : isNanBits a = true
  · have h1 : isNanBits (sem.evalOp op (canonNan a) (canonNan b)) = true :=
      sem.nanPropLeft op _ _ (by rw [canon_nan_preserves_is_nan]; exact ha)
    have h2 : isNanBits (sem.evalOp op a b) = true := sem.nanPropLeft op _ _ ha
    rw [canon_nan_on_nan _ h1, canon_nan_on_nan _ h2]
  · by_cases hb : isNanBits b = true
    · have h1 : isNanBits (sem.evalOp op (canonNan a) (canonNan b)) = true :=
        sem.nanPropRight op _ _ (by rw [canon_nan_preserves_is_nan]; exact hb)
      have h2 : isNanBits (sem.evalOp op a b) = true := sem.nanPropRight op _ _ hb
      rw [canon_nan_on_nan _ h1, canon_nan_on_nan _ h2]
    · have ha' : isNanBits a = false := Bool.eq_false_iff.mpr ha
      have hb' : isNanBits b = false := Bool.eq_false_iff.mpr hb
      rw [canon_nan_non_nan a ha', canon_nan_non_nan b hb']
/-- info: 'ZedVerify.SlpStrictIeee.sink_canon_across_op' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.sink_canon_across_op

inductive FpExpr where
  | leaf (w : Nat)
  | bin (op : SlpFpOp) (l r : FpExpr)
  deriving Repr, DecidableEq

def evalRaw (sem : IeeeSemantics) : FpExpr → Nat
  | .leaf w => w
  | .bin op l r => sem.evalOp op (evalRaw sem l) (evalRaw sem r)

def evalEagerCanon (sem : IeeeSemantics) : FpExpr → Nat
  | .leaf w => canonNan w
  | .bin op l r => canonNan (sem.evalOp op (evalEagerCanon sem l) (evalEagerCanon sem r))

/-- Theorem 15 (Arbitrary-Depth Boundary Canonicalization): Boundary-only equals eager per-op. -/
theorem boundary_canon_eq_eager_canon (sem : IeeeSemantics) (e : FpExpr) :
    canonNan (evalRaw sem e) = evalEagerCanon sem e := by
  induction e with
  | leaf w => rfl
  | bin op l r ihl ihr =>
      simp only [evalRaw, evalEagerCanon, ← ihl, ← ihr]
      exact (sink_canon_across_op sem op (evalRaw sem l) (evalRaw sem r)).symm
/-- info: 'ZedVerify.SlpStrictIeee.boundary_canon_eq_eager_canon' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.boundary_canon_eq_eager_canon

/-- Theorem 16 (Vector Boundary Canonicalization): Exit-only vector canon equals per-lane eager. -/
theorem vec_boundary_canon_eq_eager (sem : IeeeSemantics) (w : SlpWidth) (op : SlpFpOp)
    (lhs rhs : Fin w.lanes → Nat) (i : Fin w.lanes) :
    canonNan (evalSimdVec sem w op (fun j => canonNan (lhs j)) (fun j => canonNan (rhs j)) i) =
      canonNan (evalSimdVec sem w op lhs rhs i) :=
  sink_canon_across_op sem op (lhs i) (rhs i)
/-- info: 'ZedVerify.SlpStrictIeee.vec_boundary_canon_eq_eager' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.vec_boundary_canon_eq_eager

def obsToBits (w : Nat) : Nat := canonNan w
def obsTotalOrder (a b : Nat) : Ordering :=
  compare (totalOrderKey (canonNan a)) (totalOrderKey (canonNan b))
def obsHash (h : Nat → Nat) (w : Nat) : Nat := h (canonNan w)

def obsMin (a b : Nat) : Nat :=
  let ca := canonNan a; let cb := canonNan b
  if isNanBits ca || isNanBits cb then canonNanBits
  else if totalOrderKey ca ≤ totalOrderKey cb then ca else cb

def obsMax (a b : Nat) : Nat :=
  let ca := canonNan a; let cb := canonNan b
  if isNanBits ca || isNanBits cb then canonNanBits
  else if totalOrderKey ca ≤ totalOrderKey cb then cb else ca

/-- Theorem 17: `toBits` cannot distinguish boundary-only from eager canonicalization. -/
theorem obs_toBits_indistinguishable (sem : IeeeSemantics) (e : FpExpr) :
    obsToBits (evalRaw sem e) = obsToBits (evalEagerCanon sem e) := by
  unfold obsToBits
  rw [← boundary_canon_eq_eager_canon sem e, canon_nan_idempotent]
/-- info: 'ZedVerify.SlpStrictIeee.obs_toBits_indistinguishable' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.obs_toBits_indistinguishable

/-- Theorem 18: `totalOrder` cannot distinguish boundary-only from eager canonicalization. -/
theorem obs_totalOrder_indistinguishable (sem : IeeeSemantics) (e1 e2 : FpExpr) :
    obsTotalOrder (evalRaw sem e1) (evalRaw sem e2) =
      obsTotalOrder (evalEagerCanon sem e1) (evalEagerCanon sem e2) := by
  unfold obsTotalOrder
  rw [← boundary_canon_eq_eager_canon sem e1, ← boundary_canon_eq_eager_canon sem e2,
      canon_nan_idempotent, canon_nan_idempotent]
/-- info: 'ZedVerify.SlpStrictIeee.obs_totalOrder_indistinguishable' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.obs_totalOrder_indistinguishable

/-- Theorem 19: `hash` cannot distinguish boundary-only from eager canonicalization. -/
theorem obs_hash_indistinguishable (sem : IeeeSemantics) (h : Nat → Nat) (e : FpExpr) :
    obsHash h (evalRaw sem e) = obsHash h (evalEagerCanon sem e) := by
  unfold obsHash
  rw [← boundary_canon_eq_eager_canon sem e, canon_nan_idempotent]
/-- info: 'ZedVerify.SlpStrictIeee.obs_hash_indistinguishable' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.obs_hash_indistinguishable

/-- Theorem 20: `min` and `max` cannot distinguish boundary-only from eager canonicalization. -/
theorem obs_min_max_indistinguishable (sem : IeeeSemantics) (e1 e2 : FpExpr) :
    obsMin (evalRaw sem e1) (evalRaw sem e2) =
      obsMin (evalEagerCanon sem e1) (evalEagerCanon sem e2) ∧
    obsMax (evalRaw sem e1) (evalRaw sem e2) =
      obsMax (evalEagerCanon sem e1) (evalEagerCanon sem e2) := by
  constructor
  · unfold obsMin
    rw [← boundary_canon_eq_eager_canon sem e1, ← boundary_canon_eq_eager_canon sem e2,
        canon_nan_idempotent, canon_nan_idempotent]
  · unfold obsMax
    rw [← boundary_canon_eq_eager_canon sem e1, ← boundary_canon_eq_eager_canon sem e2,
        canon_nan_idempotent, canon_nan_idempotent]
/-- info: 'ZedVerify.SlpStrictIeee.obs_min_max_indistinguishable' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.obs_min_max_indistinguishable

/-- Theorem 21 (Negative Control): Uncanonicalized NaN payloads leak raw bits & order keys. -/
theorem neg_uncanon_nan_payloads_distinguishable :
    let nanA : Nat := 0x7ff8000000000001
    let nanB : Nat := 0xfff8000000000002
    isNanBits nanA = true ∧ isNanBits nanB = true ∧
    nanA ≠ nanB ∧ totalOrderKey nanA ≠ totalOrderKey nanB ∧
    obsToBits nanA = obsToBits nanB ∧ obsTotalOrder nanA nanB = .eq := by decide
/-- info: 'ZedVerify.SlpStrictIeee.neg_uncanon_nan_payloads_distinguishable' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.neg_uncanon_nan_payloads_distinguishable

/-! ## 3. Fail-Closed `#secret`-Tainted Gather & `@cryptosafe` Rejection -/
inductive MemAccessKind where | vecLoad | vecStore | gather deriving Repr, DecidableEq
inductive TaintLevel where | pubData | secret deriving Repr, DecidableEq

def resolveTaint : Option TaintLevel → TaintLevel
  | some t => t | none => .secret

structure GatherReq where
  kind : MemAccessKind
  regCryptosafe : Bool
  arrTaint : Option TaintLevel
  idxTaint : Option TaintLevel
  valTaint : Option TaintLevel
  outTaint : Option TaintLevel
  lanes : SlpWidth
  deriving Repr, DecidableEq

def reqHasSecret (r : GatherReq) : Bool :=
  resolveTaint r.arrTaint == .secret || resolveTaint r.idxTaint == .secret ||
  resolveTaint r.valTaint == .secret || resolveTaint r.outTaint == .secret

def allowMemPack (r : GatherReq) : Bool :=
  !(r.regCryptosafe || reqHasSecret r)

def propagateNodeTaint (tainted : Nat → Bool) (ins : List Nat) (out : Nat) : Nat → Bool :=
  if ins.any tainted then fun v => if v == out then true else tainted v else tainted

/-- Theorem 22 (`#secret`-Tainted Gather Index): Rejected fail-closed. -/
theorem secret_idx_gather_rejected (r : GatherReq) (h : r.idxTaint = some .secret) :
    allowMemPack r = false := by simp [allowMemPack, reqHasSecret, resolveTaint, h]
/-- info: 'ZedVerify.SlpStrictIeee.secret_idx_gather_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.secret_idx_gather_rejected

/-- Theorem 23 (Unknown/Missing Taint): Missing index or array taint fails closed (`false`). -/
theorem unknown_taint_gather_rejected_fail_closed (r : GatherReq)
    (h : r.idxTaint = none ∨ r.arrTaint = none) : allowMemPack r = false := by
  rcases h with hIdx | hArr
  · simp [allowMemPack, reqHasSecret, resolveTaint, hIdx]
  · simp [allowMemPack, reqHasSecret, resolveTaint, hArr]
/-- info: 'ZedVerify.SlpStrictIeee.unknown_taint_gather_rejected_fail_closed' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.unknown_taint_gather_rejected_fail_closed

/-- Theorem 24 (`@cryptosafe` Region): Rejects all memory/gather packs unconditionally. -/
theorem cryptosafe_region_rejects_mem_pack (r : GatherReq) (h : r.regCryptosafe = true) :
    allowMemPack r = false := by simp [allowMemPack, h]
/-- info: 'ZedVerify.SlpStrictIeee.cryptosafe_region_rejects_mem_pack' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.cryptosafe_region_rejects_mem_pack

/-- Theorem 25 (Taint Monotonicity): `propagateNodeTaint` never untaints a `#secret` value. -/
theorem propagate_taint_monotone (tainted : Nat → Bool) (ins : List Nat) (out v : Nat)
    (hv : tainted v = true) : propagateNodeTaint tainted ins out v = true := by
  unfold propagateNodeTaint
  split
  · by_cases heq : v = out
    · simp [heq]
    · simp [beq_false_of_ne heq, hv]
  · exact hv
/-- info: 'ZedVerify.SlpStrictIeee.propagate_taint_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.propagate_taint_monotone

/-- Theorem 26 (Taint Soundness): Any `#secret` input taints the node output. -/
theorem propagate_taint_sound (tainted : Nat → Bool) (ins : List Nat) (out x : Nat)
    (hMem : x ∈ ins) (hSec : tainted x = true) :
    propagateNodeTaint tainted ins out out = true := by
  have hAny : ins.any tainted = true := List.any_eq_true.mpr ⟨x, hMem, hSec⟩
  simp [propagateNodeTaint, hAny]
/-- info: 'ZedVerify.SlpStrictIeee.propagate_taint_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.propagate_taint_sound

/-- Theorem 27 (Positive & Negative Admission Controls): Public `vecLoad` admitted, secret gather rejected. -/
theorem gather_admission_controls :
    allowMemPack {
      kind := .vecLoad, regCryptosafe := false, arrTaint := some .pubData,
      idxTaint := some .pubData, valTaint := some .pubData, outTaint := some .pubData,
      lanes := .w4
    } = true ∧
    allowMemPack {
      kind := .gather, regCryptosafe := false, arrTaint := some .pubData,
      idxTaint := some .secret, valTaint := some .pubData, outTaint := some .pubData,
      lanes := .w4
    } = false := by decide
/-- info: 'ZedVerify.SlpStrictIeee.gather_admission_controls' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.SlpStrictIeee.gather_admission_controls

end ZedVerify.SlpStrictIeee
