/-
  ZedVerify.ClosureDefuncSwitch — Zero-Trust Lean 4 (`--trust=0`) Proofs for
  `crates/zed-opt/src/closure_defunc/`:
  (1) Direct unboxed `FuncDef` specialization with explicit capture parameters
      preserves exact observational equivalence (`ok`, `fail` atom, `@fuel`),
  (2) Closed-set `Gamma` tag switches (`<= 4` tags) with asymmetric capture
      arities across variants index safely via bounds-guarded capture lookups
      (proving impossibility of asymmetric capture-index OOB panics),
  (3) Dead closure & pure factory pruning preserves `@fuel` and failure-atom
      behavior, with `@cryptosafe` isolation and fail-closed negative controls.
-/
namespace ZedVerify.ClosureDefuncSwitch
def MAX_SWITCH_TAGS : Nat := 4
inductive Outcome (α : Type) where
  | ok (val : α) (fuelLeft : Nat)
  | fail (atom : Nat) (fuelLeft : Nat)
  | outOfFuel
  deriving Repr, DecidableEq
def Outcome.bind {α β : Type} : Outcome α → (α → Nat → Outcome β) → Outcome β
  | .ok v f, k => k v f
  | .fail a f, _ => .fail a f
  | .outOfFuel, _ => .outOfFuel

/-! ## 1. Direct Unboxed `FuncDef` Specialization & Capture Parameters -/
structure BoxedClosure where
  paramArity : Nat
  captures : List Int
  body : List Int → List Int → Nat → Outcome Int
structure SpecFuncDef where
  paramArity : Nat
  capArity : Nat
  exported : Bool
  body : List Int → Nat → Outcome Int
def SpecFuncDef.totalArity (sf : SpecFuncDef) : Nat := sf.paramArity + sf.capArity
def evalIndirect (cl : BoxedClosure) (args : List Int) (fuel : Nat) : Outcome Int :=
  cl.body args cl.captures fuel
def specializeLambda (cl : BoxedClosure) : SpecFuncDef :=
  { paramArity := cl.paramArity, capArity := cl.captures.length, exported := false
    body := fun flat fuel => cl.body (flat.take cl.paramArity) (flat.drop cl.paramArity) fuel }
def evalDirect (sf : SpecFuncDef) (args caps : List Int) (fuel : Nat) : Outcome Int :=
  sf.body (args ++ caps) fuel
theorem unbox_split_exact (args caps : List Int) :
    (args ++ caps).take args.length = args ∧ (args ++ caps).drop args.length = caps :=
  ⟨List.take_left, List.drop_left⟩
/-- info: 'ZedVerify.ClosureDefuncSwitch.unbox_split_exact' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.unbox_split_exact
theorem unbox_capture_slot_exact (args caps : List Int) (i : Nat) :
    (args ++ caps)[args.length + i]? = caps[i]? := by
  rw [List.getElem?_append_right (by omega)]
  have h : args.length + i - args.length = i := by omega
  rw [h]
/-- info: 'ZedVerify.ClosureDefuncSwitch.unbox_capture_slot_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.unbox_capture_slot_exact
theorem direct_spec_obs_equiv (cl : BoxedClosure) (args : List Int) (fuel : Nat)
    (harity : args.length = cl.paramArity) :
    evalDirect (specializeLambda cl) args cl.captures fuel = evalIndirect cl args fuel := by
  unfold evalDirect specializeLambda evalIndirect
  simp only [← harity, List.take_left, List.drop_left]
/-- info: 'ZedVerify.ClosureDefuncSwitch.direct_spec_obs_equiv' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.direct_spec_obs_equiv
theorem direct_spec_arity_and_private (cl : BoxedClosure) :
    (specializeLambda cl).exported = false ∧
    (specializeLambda cl).totalArity = cl.paramArity + cl.captures.length :=
  ⟨rfl, rfl⟩
/-- info: 'ZedVerify.ClosureDefuncSwitch.direct_spec_arity_and_private' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.direct_spec_arity_and_private
def gatherByIndices (src : List Int) (idxs : List Nat) : List Int :=
  idxs.map (fun i => src.getD i 0)
def mkFactoryClosure (paramArity : Nat) (body : List Int → List Int → Nat → Outcome Int)
    (capIdxs : List Nat) (factoryArgs : List Int) : BoxedClosure :=
  { paramArity := paramArity, captures := gatherByIndices factoryArgs capIdxs, body := body }
theorem factory_inline_direct_spec_equiv (paramArity : Nat)
    (body : List Int → List Int → Nat → Outcome Int)
    (capIdxs : List Nat) (factoryArgs callArgs : List Int) (fuel : Nat)
    (harity : callArgs.length = paramArity) :
    let cl := mkFactoryClosure paramArity body capIdxs factoryArgs
    evalDirect (specializeLambda cl) callArgs (gatherByIndices factoryArgs capIdxs) fuel =
      evalIndirect cl callArgs fuel :=
  direct_spec_obs_equiv (mkFactoryClosure paramArity body capIdxs factoryArgs) callArgs fuel harity
/-- info: 'ZedVerify.ClosureDefuncSwitch.factory_inline_direct_spec_equiv' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.factory_inline_direct_spec_equiv
theorem helper_spec_capture_forwarding_equiv (cl : BoxedClosure)
    (preArgs postArgs : List Int) (fuel : Nat)
    (harity : (preArgs ++ postArgs).length = cl.paramArity) :
    evalDirect (specializeLambda cl) (preArgs ++ postArgs) cl.captures fuel =
      evalIndirect cl (preArgs ++ postArgs) fuel :=
  direct_spec_obs_equiv cl (preArgs ++ postArgs) fuel harity
/-- info: 'ZedVerify.ClosureDefuncSwitch.helper_spec_capture_forwarding_equiv' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.helper_spec_capture_forwarding_equiv
def evalIndirectSeq : List (BoxedClosure × List Int) → Int → Nat → Outcome Int
  | [], acc, fuel => .ok acc fuel
  | (cl, args) :: rest, acc, fuel =>
      (evalIndirect cl (acc :: args) fuel).bind (fun v f => evalIndirectSeq rest v f)
def evalDirectSeq : List (SpecFuncDef × List Int × List Int) → Int → Nat → Outcome Int
  | [], acc, fuel => .ok acc fuel
  | (sf, args, caps) :: rest, acc, fuel =>
      (evalDirect sf (acc :: args) caps fuel).bind (fun v f => evalDirectSeq rest v f)
theorem direct_spec_seq_composition_equiv
    (calls : List (BoxedClosure × List Int)) (acc : Int) (fuel : Nat)
    (harities : ∀ p ∈ calls, (p.2.length + 1) = p.1.paramArity) :
    evalDirectSeq (calls.map (fun p => (specializeLambda p.1, p.2, p.1.captures))) acc fuel =
      evalIndirectSeq calls acc fuel := by
  induction calls generalizing acc fuel with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.map_cons, evalDirectSeq, evalIndirectSeq]
      have hhd : (acc :: hd.2).length = hd.1.paramArity := by
        simpa [List.length_cons] using harities hd (by simp)
      rw [direct_spec_obs_equiv hd.1 (acc :: hd.2) fuel hhd]
      cases evalIndirect hd.1 (acc :: hd.2) fuel with
      | ok v f => exact ih v f (fun p hp => harities p (by simp [hp]))
      | fail _ _ => rfl | outOfFuel => rfl
/-- info: 'ZedVerify.ClosureDefuncSwitch.direct_spec_seq_composition_equiv' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.direct_spec_seq_composition_equiv

/-! ## 2. Closed-Set Asymmetric `Gamma` Tag Switches (`<= 4` Tags) & Bounds-Guarded Lookups -/
def totalCapSlots : List Nat → Nat
  | [] => 0 | a :: rest => a + totalCapSlots rest
def variantOffset : List Nat → Nat → Nat
  | [], _ => 0 | _, 0 => 0 | a :: rest, v + 1 => a + variantOffset rest v
def safeCapLookup (flat : List Int) (idx : Nat) : Option Int := flat[idx]?
def gatherCapsSafe (flat : List Int) (off : Nat) : Nat → Option (List Int)
  | 0 => some []
  | len + 1 =>
      match safeCapLookup flat off, gatherCapsSafe flat (off + 1) len with
      | some v, some rest => some (v :: rest)
      | _, _ => none
def packAsymGammaCaps (arities : List Nat) (activeTag : Nat) (activeCaps defaults : List Int) :
    List Int :=
  (List.range (totalCapSlots arities)).map (fun slot =>
    let off := variantOffset arities activeTag
    let arity := arities.getD activeTag 0
    if off ≤ slot ∧ slot < off + arity then activeCaps.getD (slot - off) 0
    else defaults.getD slot 0)
theorem closed_set_tag_bound (k tag : Nat) (hk : 2 ≤ k ∧ k ≤ MAX_SWITCH_TAGS) (ht : tag < k) :
    tag < MAX_SWITCH_TAGS := by unfold MAX_SWITCH_TAGS at *; omega
/-- info: 'ZedVerify.ClosureDefuncSwitch.closed_set_tag_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.closed_set_tag_bound
theorem variant_offset_add_arity_le (arities : List Nat) (v : Nat) (hv : v < arities.length) :
    variantOffset arities v + arities[v]'hv ≤ totalCapSlots arities := by
  induction arities generalizing v with
  | nil => simp at hv
  | cons a rest ih =>
      cases v with
      | zero => simp only [variantOffset, totalCapSlots, List.getElem_cons_zero]; omega
      | succ v' =>
          have hsub := ih v' (Nat.lt_of_succ_lt_succ hv)
          simp only [variantOffset, totalCapSlots, List.getElem_cons_succ]; omega
/-- info: 'ZedVerify.ClosureDefuncSwitch.variant_offset_add_arity_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.variant_offset_add_arity_le
theorem asymmetric_layout_offset_bounds (arities : List Nat) (v c : Nat)
    (hv : v < arities.length) (hc : c < arities[v]'hv) :
    variantOffset arities v + c < totalCapSlots arities := by
  have hle := variant_offset_add_arity_le arities v hv; omega
/-- info: 'ZedVerify.ClosureDefuncSwitch.asymmetric_layout_offset_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.asymmetric_layout_offset_bounds
theorem asymmetric_offset_monotone (arities : List Nat) (v₁ v₂ : Nat)
    (h12 : v₁ < v₂) (h2 : v₂ < arities.length) :
    variantOffset arities v₁ + arities[v₁]'(Nat.lt_trans h12 h2) ≤ variantOffset arities v₂ := by
  induction arities generalizing v₁ v₂ with
  | nil => simp at h2
  | cons a rest ih =>
      cases v₁ with
      | zero =>
          cases v₂ with
          | zero => omega
          | succ v₂' => simp only [variantOffset, List.getElem_cons_zero]; omega
      | succ v₁' =>
          cases v₂ with
          | zero => omega
          | succ v₂' =>
              have hsub := ih v₁' v₂' (Nat.lt_of_succ_lt_succ h12) (Nat.lt_of_succ_lt_succ h2)
              simp only [variantOffset, List.getElem_cons_succ]; omega
/-- info: 'ZedVerify.ClosureDefuncSwitch.asymmetric_offset_monotone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.asymmetric_offset_monotone
theorem asymmetric_layout_disjoint (arities : List Nat) (v₁ v₂ c₁ c₂ : Nat)
    (h12 : v₁ < v₂) (h2 : v₂ < arities.length)
    (hc₁ : c₁ < arities[v₁]'(Nat.lt_trans h12 h2)) :
    variantOffset arities v₁ + c₁ < variantOffset arities v₂ + c₂ := by
  have hmono := asymmetric_offset_monotone arities v₁ v₂ h12 h2; omega
/-- info: 'ZedVerify.ClosureDefuncSwitch.asymmetric_layout_disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.asymmetric_layout_disjoint
theorem gather_caps_safe_in_bounds (flat : List Int) (off len : Nat)
    (hb : off + len ≤ flat.length) :
    ∃ caps, gatherCapsSafe flat off len = some caps ∧
      ∃ (hlen : caps.length = len),
      ∀ (i : Nat) (hi : i < len), caps[i]'(hlen ▸ hi) = flat[off + i]'(by omega) := by
  induction len generalizing off with
  | zero => exact ⟨[], rfl, rfl, fun i hi => by omega⟩
  | succ len' ih =>
      have hhead : off < flat.length := by omega
      obtain ⟨rest, hrest, hlen, hget⟩ := ih (off + 1) (by omega)
      refine ⟨flat[off]'hhead :: rest, ?_, by simp [hlen], ?_⟩
      · simp [gatherCapsSafe, safeCapLookup, List.getElem?_eq_getElem hhead, hrest]
      · intro i hi
        cases i with
        | zero => simp
        | succ i' =>
            have hidx : off + 1 + i' = off + (i' + 1) := by omega
            simpa [hidx] using hget i' (by omega)
/-- info: 'ZedVerify.ClosureDefuncSwitch.gather_caps_safe_in_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.gather_caps_safe_in_bounds
theorem bounds_guarded_lookup_never_oob (arities : List Nat) (flat : List Int) (v : Nat)
    (hv : v < arities.length) (hflat : flat.length = totalCapSlots arities) :
    ∃ caps, gatherCapsSafe flat (variantOffset arities v) (arities[v]'hv) = some caps ∧
      caps.length = arities[v]'hv := by
  have hbound : variantOffset arities v + arities[v]'hv ≤ flat.length := by
    rw [hflat]; exact variant_offset_add_arity_le arities v hv
  obtain ⟨caps, hsome, hlen, _⟩ :=
    gather_caps_safe_in_bounds flat (variantOffset arities v) (arities[v]'hv) hbound
  exact ⟨caps, hsome, hlen⟩
/-- info: 'ZedVerify.ClosureDefuncSwitch.bounds_guarded_lookup_never_oob' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.bounds_guarded_lookup_never_oob
theorem asymmetric_gamma_pack_roundtrip (arities : List Nat) (activeTag : Nat)
    (activeCaps defaults : List Int)
    (hv : activeTag < arities.length) (hcaps : activeCaps.length = arities[activeTag]'hv) :
    gatherCapsSafe (packAsymGammaCaps arities activeTag activeCaps defaults)
      (variantOffset arities activeTag) (arities[activeTag]'hv) = some activeCaps := by
  have hflat_len : (packAsymGammaCaps arities activeTag activeCaps defaults).length =
      totalCapSlots arities := by simp [packAsymGammaCaps]
  have hbound : variantOffset arities activeTag + arities[activeTag]'hv ≤
      (packAsymGammaCaps arities activeTag activeCaps defaults).length := by
    rw [hflat_len]; exact variant_offset_add_arity_le arities activeTag hv
  obtain ⟨caps, hsome, hlen, hget⟩ := gather_caps_safe_in_bounds
    (packAsymGammaCaps arities activeTag activeCaps defaults)
    (variantOffset arities activeTag) (arities[activeTag]'hv) hbound
  rw [hsome]; congr 1
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  rw [hget i (by omega)]
  have harity_eq : arities.getD activeTag 0 = arities[activeTag]'hv := by
    simp [List.getD, List.getElem?_eq_getElem hv]
  have hsub : variantOffset arities activeTag + i - variantOffset arities activeTag = i := by omega
  have hcond : variantOffset arities activeTag ≤ variantOffset arities activeTag + i ∧
      variantOffset arities activeTag + i <
        variantOffset arities activeTag + arities[activeTag]'hv := by omega
  simp only [packAsymGammaCaps, List.getElem_map, List.getElem_range, harity_eq, hsub]
  simp [hcond, List.getElem?_eq_getElem hi2]
/--
info: 'ZedVerify.ClosureDefuncSwitch.asymmetric_gamma_pack_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.asymmetric_gamma_pack_roundtrip
structure SwitchArmSpec where
  paramArity : Nat
  capArity : Nat
  body : List Int → List Int → Nat → Outcome Int
def evalAsymSwitch (arms : List SwitchArmSpec) (tag : Nat) (flatCaps args : List Int)
    (fuel : Nat) : Option (Outcome Int) :=
  if 2 ≤ arms.length ∧ arms.length ≤ MAX_SWITCH_TAGS then
    match arms[tag]? with
    | none => none
    | some arm =>
        let arities := arms.map SwitchArmSpec.capArity
        match gatherCapsSafe flatCaps (variantOffset arities tag) arm.capArity with
        | none => none
        | some caps =>
            let sf : SpecFuncDef :=
              { paramArity := arm.paramArity, capArity := arm.capArity, exported := false
                body := fun flat f =>
                  arm.body (flat.take arm.paramArity) (flat.drop arm.paramArity) f }
            some (evalDirect sf args caps fuel)
  else none
theorem asymmetric_switch_obs_equiv (arms : List SwitchArmSpec) (tag : Nat)
    (activeCaps defaults args : List Int) (fuel : Nat)
    (hk : 2 ≤ arms.length ∧ arms.length ≤ MAX_SWITCH_TAGS) (htag : tag < arms.length)
    (hcap_len : activeCaps.length = (arms[tag]'htag).capArity)
    (harg_len : args.length = (arms[tag]'htag).paramArity) :
    let arities := arms.map SwitchArmSpec.capArity
    let flatCaps := packAsymGammaCaps arities tag activeCaps defaults
    let origCl : BoxedClosure :=
      { paramArity := (arms[tag]'htag).paramArity, captures := activeCaps
        body := (arms[tag]'htag).body }
    evalAsymSwitch arms tag flatCaps args fuel = some (evalIndirect origCl args fuel) := by
  intro arities flatCaps origCl
  have htag_ar : tag < arities.length := by simpa [arities] using htag
  have har_eq : arities[tag]'htag_ar = (arms[tag]'htag).capArity := by simp [arities]
  have hround := asymmetric_gamma_pack_roundtrip arities tag activeCaps defaults htag_ar
    (by simpa [har_eq] using hcap_len)
  simp only [evalAsymSwitch, hk, and_self, ↓reduceIte, List.getElem?_eq_getElem htag]
  have hgather : gatherCapsSafe flatCaps (variantOffset arities tag) (arms[tag]'htag).capArity =
      some activeCaps := by simpa [flatCaps, arities, har_eq] using hround
  simp only [arities] at hgather; rw [hgather]
  simp only [evalDirect, evalIndirect, origCl, ← harg_len, List.take_left, List.drop_left]
/-- info: 'ZedVerify.ClosureDefuncSwitch.asymmetric_switch_obs_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.asymmetric_switch_obs_equiv
def gatherByPosSafe (fwdVals : List Int) : List Nat → Option (List Int)
  | [] => some []
  | p :: ps =>
      match safeCapLookup fwdVals p, gatherByPosSafe fwdVals ps with
      | some v, some rest => some (v :: rest)
      | _, _ => none
theorem switch_fwd_dedup_in_bounds (fwdVals : List Int) (capPos : List Nat)
    (hin : ∀ p ∈ capPos, p < fwdVals.length) :
    ∃ caps, gatherByPosSafe fwdVals capPos = some caps ∧ caps.length = capPos.length := by
  induction capPos with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons p ps ih =>
      have hp : p < fwdVals.length := hin p (by simp)
      obtain ⟨rest, hrest, hlen⟩ := ih (fun q hq => hin q (by simp [hq]))
      refine ⟨fwdVals[p]'hp :: rest, ?_, by simp [hlen]⟩
      simp [gatherByPosSafe, safeCapLookup, List.getElem?_eq_getElem hp, hrest]
/-- info: 'ZedVerify.ClosureDefuncSwitch.switch_fwd_dedup_in_bounds' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.switch_fwd_dedup_in_bounds
theorem switch_tag_oob_fails_closed (arms : List SwitchArmSpec) (tag : Nat)
    (flatCaps args : List Int) (fuel : Nat)
    (hbad : arms.length < 2 ∨ MAX_SWITCH_TAGS < arms.length ∨ arms.length ≤ tag) :
    evalAsymSwitch arms tag flatCaps args fuel = none := by
  unfold evalAsymSwitch MAX_SWITCH_TAGS at *
  rcases hbad with h1 | h2 | h3
  · have : ¬ (2 ≤ arms.length ∧ arms.length ≤ 4) := by omega
    simp [this]
  · have : ¬ (2 ≤ arms.length ∧ arms.length ≤ 4) := by omega
    simp [this]
  · split
    · simp [List.getElem?_eq_none h3]
    · rfl
/-- info: 'ZedVerify.ClosureDefuncSwitch.switch_tag_oob_fails_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.switch_tag_oob_fails_closed
theorem asymmetric_capture_oob_negative_control (flat : List Int) (idx : Nat)
    (hoob : flat.length ≤ idx) : safeCapLookup flat idx = none :=
  List.getElem?_eq_none hoob
/-- info: 'ZedVerify.ClosureDefuncSwitch.asymmetric_capture_oob_negative_control' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.asymmetric_capture_oob_negative_control

/-! ## 3. Dead Closure Pruning Preserves `@fuel` & Failure-Atom Behavior -/
inductive RegionNode where
  | lambdaAlloc (useCount : Nat)
  | factoryCall (isPure : Bool) (useCount : Nat) (fuelCost : Nat) (failAtom : Option Nat)
  | liveOp (fuelCost : Nat) (failAtom : Option Nat) (delta : Int)
  deriving Repr, DecidableEq
def stepNode (n : RegionNode) (acc : Int) (fuel : Nat) : Outcome Int :=
  match n with
  | .lambdaAlloc _ => .ok acc fuel
  | .factoryCall _ _ cost fa =>
      if fuel < cost then .outOfFuel
      else match fa with | some atom => .fail atom (fuel - cost) | none => .ok acc (fuel - cost)
  | .liveOp cost fa delta =>
      if fuel < cost then .outOfFuel
      else match fa with | some atom => .fail atom (fuel - cost) | none => .ok (acc + delta) (fuel - cost)
def isPrunable (n : RegionNode) : Bool :=
  match n with
  | .lambdaAlloc u => u == 0
  | .factoryCall pure u cost fa => pure && (u == 0) && (cost == 0) && fa.isNone
  | .liveOp _ _ _ => false
def evalRegion : List RegionNode → Int → Nat → Outcome Int
  | [], acc, fuel => .ok acc fuel
  | n :: rest, acc, fuel => (stepNode n acc fuel).bind (fun v f => evalRegion rest v f)
def pruneRegion (inCryptosafe : Bool) (nodes : List RegionNode) : List RegionNode :=
  if inCryptosafe then nodes else nodes.filter (fun n => !isPrunable n)
theorem prunable_node_is_noop (n : RegionNode) (acc : Int) (fuel : Nat)
    (hp : isPrunable n = true) : stepNode n acc fuel = .ok acc fuel := by
  cases n with
  | lambdaAlloc _ => rfl
  | factoryCall pure u cost fa =>
      simp only [isPrunable, Bool.and_eq_true, beq_iff_eq] at hp
      rcases hp with ⟨⟨⟨_, _⟩, hcost⟩, hfa⟩
      cases fa with | none => simp [stepNode, hcost] | some _ => simp at hfa
  | liveOp _ _ _ => simp [isPrunable] at hp
/-- info: 'ZedVerify.ClosureDefuncSwitch.prunable_node_is_noop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.prunable_node_is_noop
theorem prune_region_trace_preserves_outcome (inCryptosafe : Bool)
    (nodes : List RegionNode) (acc : Int) (fuel : Nat) :
    evalRegion (pruneRegion inCryptosafe nodes) acc fuel = evalRegion nodes acc fuel := by
  cases inCryptosafe with
  | true => rfl
  | false =>
      unfold pruneRegion; simp only [Bool.false_eq_true, ↓reduceIte]
      induction nodes generalizing acc fuel with
      | nil => rfl
      | cons hd tl ih =>
          simp only [List.filter_cons]
          cases hp : isPrunable hd with
          | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalRegion]
              rw [prunable_node_is_noop hd acc fuel hp]; exact ih acc fuel
          | false =>
              simp only [Bool.not_false, ↓reduceIte, evalRegion]
              cases stepNode hd acc fuel with
              | ok v f => exact ih v f | fail _ _ => rfl | outOfFuel => rfl
/--
info: 'ZedVerify.ClosureDefuncSwitch.prune_region_trace_preserves_outcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.prune_region_trace_preserves_outcome
theorem prune_dead_lambda_preserves_fuel_and_fail
    (rest : List RegionNode) (acc : Int) (fuel : Nat) :
    evalRegion (pruneRegion false (.lambdaAlloc 0 :: rest)) acc fuel =
      evalRegion (.lambdaAlloc 0 :: rest) acc fuel :=
  prune_region_trace_preserves_outcome false (.lambdaAlloc 0 :: rest) acc fuel
/--
info: 'ZedVerify.ClosureDefuncSwitch.prune_dead_lambda_preserves_fuel_and_fail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.prune_dead_lambda_preserves_fuel_and_fail
def removeAt {α : Type} : List α → Nat → List α
  | [], _ => [] | _ :: xs, 0 => xs | x :: xs, k + 1 => x :: removeAt xs k
theorem prune_unused_param_slot_preserves_env (params : List Int) (k i : Nat) :
    (i < k → (removeAt params k)[i]? = params[i]?) ∧
    (k ≤ i → (removeAt params k)[i]? = params[i + 1]?) := by
  induction params generalizing k i with
  | nil => simp [removeAt]
  | cons x xs ih =>
      cases k with
      | zero => exact ⟨fun h => by omega, fun _ => by simp [removeAt]⟩
      | succ k' =>
          cases i with
          | zero => exact ⟨fun _ => by simp [removeAt], fun h => by omega⟩
          | succ i' =>
              exact ⟨fun h => by simp only [removeAt, List.getElem?_cons_succ]; exact (ih k' i').1 (by omega),
                     fun h => by simp only [removeAt, List.getElem?_cons_succ]; exact (ih k' i').2 (by omega)⟩
/-- info: 'ZedVerify.ClosureDefuncSwitch.prune_unused_param_slot_preserves_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.prune_unused_param_slot_preserves_env
theorem prune_cryptosafe_region_untouched (nodes : List RegionNode) :
    pruneRegion true nodes = nodes := rfl
/-- info: 'ZedVerify.ClosureDefuncSwitch.prune_cryptosafe_region_untouched' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.prune_cryptosafe_region_untouched
theorem prune_impure_or_failing_factory_counterexample :
    isPrunable (.factoryCall false 0 1 none) = false ∧
    isPrunable (.factoryCall true 0 1 none) = false ∧
    isPrunable (.factoryCall true 0 0 (some 7)) = false ∧
    evalRegion [.factoryCall true 0 0 (some 7)] 0 10 ≠ evalRegion [] 0 10 ∧
    evalRegion [.factoryCall true 0 3 none] 0 2 ≠ evalRegion [] 0 2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩
/-- info: 'ZedVerify.ClosureDefuncSwitch.prune_impure_or_failing_factory_counterexample' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.prune_impure_or_failing_factory_counterexample
theorem prune_live_closure_rejected (u : Nat) (hu : u > 0) :
    isPrunable (.lambdaAlloc u) = false := by
  simp only [isPrunable, beq_eq_false_iff_ne]; omega
/-- info: 'ZedVerify.ClosureDefuncSwitch.prune_live_closure_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.prune_live_closure_rejected

/-! ## 4. Concrete Asymmetric 4-Tag Switch Witness (`[0, 3, 1, 2]` Captures) -/
def sampleArms4 : List SwitchArmSpec :=
  [ { paramArity := 1, capArity := 0,
      body := fun args _ fuel => if fuel == 0 then .outOfFuel else .ok (args.getD 0 0 + 1) (fuel - 1) },
    { paramArity := 1, capArity := 3,
      body := fun args caps fuel =>
        if fuel < 2 then .outOfFuel
        else if caps.getD 2 0 == 0 then .fail 42 (fuel - 2)
        else .ok (args.getD 0 0 * caps.getD 0 0 + caps.getD 1 0) (fuel - 2) },
    { paramArity := 1, capArity := 1,
      body := fun args caps fuel => if fuel == 0 then .outOfFuel else .ok (args.getD 0 0 - caps.getD 0 0) (fuel - 1) },
    { paramArity := 1, capArity := 2,
      body := fun args caps fuel => if fuel == 0 then .outOfFuel else .ok (args.getD 0 0 + caps.getD 0 0 + caps.getD 1 0) (fuel - 1) } ]
theorem concrete_asymmetric_4tag_witness :
    let arities := sampleArms4.map SwitchArmSpec.capArity
    let flat0 := packAsymGammaCaps arities 0 [] [9, 9, 9, 9, 9, 9]
    let flat1 := packAsymGammaCaps arities 1 [3, 5, 1] [9, 9, 9, 9, 9, 9]
    let flat1Fail := packAsymGammaCaps arities 1 [3, 5, 0] [9, 9, 9, 9, 9, 9]
    let flat2 := packAsymGammaCaps arities 2 [7] [9, 9, 9, 9, 9, 9]
    let flat3 := packAsymGammaCaps arities 3 [11, 13] [9, 9, 9, 9, 9, 9]
    totalCapSlots arities = 6 ∧
    evalAsymSwitch sampleArms4 0 flat0 [10] 5 = some (.ok 11 4) ∧
    evalAsymSwitch sampleArms4 1 flat1 [10] 5 = some (.ok 35 3) ∧
    evalAsymSwitch sampleArms4 1 flat1Fail [10] 5 = some (.fail 42 3) ∧
    evalAsymSwitch sampleArms4 1 flat1 [10] 1 = some .outOfFuel ∧
    evalAsymSwitch sampleArms4 2 flat2 [10] 5 = some (.ok 3 4) ∧
    evalAsymSwitch sampleArms4 3 flat3 [10] 5 = some (.ok 34 4) ∧
    evalAsymSwitch sampleArms4 4 flat0 [10] 5 = none ∧
    evalAsymSwitch (sampleArms4 ++ sampleArms4) 0 flat0 [10] 5 = none := by decide
/--
info: 'ZedVerify.ClosureDefuncSwitch.concrete_asymmetric_4tag_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.ClosureDefuncSwitch.concrete_asymmetric_4tag_witness

end ZedVerify.ClosureDefuncSwitch
