/-
  Zero-Trust Lean 4 Formal Soundness Proof for `RecordWith` Chain Exclusivity
  and Multi-State `Theta` Unpacking (`theta_unpack_state` / `theta_unpack_with`).
-/
namespace ZedVerify.ThetaRecordWithUnpack

def maxUnpackArity : Nat := 32

structure WithUpdate where
  key : Nat
  val : Int
deriving DecidableEq, Repr

def lookupField (k : Nat) : List (Nat × Int) → Option Int
  | [] => none
  | (k', v) :: rest => if k' == k then some v else lookupField k rest

def setField (k : Nat) (v : Int) : List (Nat × Int) → List (Nat × Int)
  | [] => []
  | (k', v') :: rest =>
    if k' == k then (k', v) :: setField k v rest
    else (k', v') :: setField k v rest

def applyWithChain : List WithUpdate → List (Nat × Int) → List (Nat × Int)
  | [], r => r
  | u :: rest, r => setField u.key u.val (applyWithChain rest r)

def resolveChainUpdate (k : Nat) : List WithUpdate → Option Int
  | [] => none
  | u :: rest => if u.key == k then some u.val else resolveChainUpdate k rest

def resolveNextField (chain : List WithUpdate) (r : List (Nat × Int)) (k : Nat) : Option Int :=
  match resolveChainUpdate k chain with
  | some v => some v
  | none => lookupField k r

def noDupKeys : List Nat → Bool
  | [] => true
  | k :: ks => !(ks.contains k) && noDupKeys ks

def allUpdatesKnown (schema : List Nat) : List WithUpdate → Bool
  | [] => true
  | u :: rest => schema.contains u.key && allUpdatesKnown schema rest

def schemaValid (schema : List Nat) (chain : List WithUpdate) : Bool :=
  !schema.isEmpty && schema.length ≤ maxUnpackArity &&
  noDupKeys schema && allUpdatesKnown schema chain

inductive UseSite where
  | resultSlot (rid : Nat) (ri : Nat) (val : Nat)
  | nodeInput  (rid : Nat) (nid : Nat) (isReturn : Bool) (inputs : List Nat)
deriving DecidableEq, Repr

def siteAllowed (bodyRid slot topVal : Nat) (chainNodes chainVals : List Nat) : UseSite → Bool
  | .resultSlot rid ri val =>
    if chainVals.contains val then rid == bodyRid && ri == slot + 1 && val == topVal else true
  | .nodeInput _ nid isReturn inputs =>
    if !isReturn && !chainNodes.contains nid then !(inputs.any (fun v => chainVals.contains v)) else true

def chainIsExclusive (bodyRid slot topVal : Nat) (chainNodes chainVals : List Nat)
    (sites : List UseSite) : Bool :=
  !chainVals.isEmpty && chainVals.contains topVal &&
  sites.all (siteAllowed bodyRid slot topVal chainNodes chainVals)

def canUnpackRecordWith (schema : List Nat) (updates : List WithUpdate)
    (bodyRid slot topVal : Nat) (chainNodes chainVals : List Nat) (sites : List UseSite) : Bool :=
  !updates.isEmpty && schemaValid schema updates &&
  chainIsExclusive bodyRid slot topVal chainNodes chainVals sites

def siteHasRemainingUse (bodyRid slot topVal : Nat) (chainNodes chainVals : List Nat) : UseSite → Bool
  | .resultSlot rid ri val =>
    chainVals.contains val && !(rid == bodyRid && ri == slot + 1 && val == topVal)
  | .nodeInput _ nid isReturn inputs =>
    !isReturn && !chainNodes.contains nid && inputs.any (fun v => chainVals.contains v)

/-! ### Part 1: `RecordWith` Chain Last-Write-Wins Semantics -/

theorem lookup_setField_same (k : Nat) (v : Int) (r : List (Nat × Int))
    (h : (lookupField k r).isSome = true) :
    lookupField k (setField k v r) = some v := by
  induction r with
  | nil => simp [lookupField] at h
  | cons hd tl ih =>
    cases hd with
    | mk k' v' =>
      cases hk : (k' == k)
      · simp [setField, lookupField, hk] at h ⊢; exact ih h
      · simp [setField, lookupField, hk]

/--
info: 'ZedVerify.ThetaRecordWithUnpack.lookup_setField_same' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ThetaRecordWithUnpack.lookup_setField_same

theorem lookup_setField_other (k k0 : Nat) (v : Int) (r : List (Nat × Int))
    (hne : (k0 == k) = false) :
    lookupField k (setField k0 v r) = lookupField k r := by
  induction r with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk k' v' =>
      cases h1 : (k' == k0)
      · cases h2 : (k' == k)
        · simp [setField, lookupField, h1, h2, ih]
        · simp [setField, lookupField, h1, h2]
      · have h2 : (k' == k) = false := by
          have hk' : k' = k0 := beq_iff_eq.mp h1
          rw [hk']; exact hne
        simp [setField, lookupField, h1, h2, ih]

/--
info: 'ZedVerify.ThetaRecordWithUnpack.lookup_setField_other' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ThetaRecordWithUnpack.lookup_setField_other

theorem lookup_setField_isSome (k k0 : Nat) (v : Int) (r : List (Nat × Int))
    (h : (lookupField k r).isSome = true) :
    (lookupField k (setField k0 v r)).isSome = true := by
  cases hEq : (k0 == k)
  · rw [lookup_setField_other k k0 v r hEq]; exact h
  · have hk : k0 = k := beq_iff_eq.mp hEq
    rw [hk, lookup_setField_same k v r h]; rfl

/--
info: 'ZedVerify.ThetaRecordWithUnpack.lookup_setField_isSome' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ThetaRecordWithUnpack.lookup_setField_isSome

theorem lookup_applyWithChain_isSome (chain : List WithUpdate) (r : List (Nat × Int)) (k : Nat)
    (h : (lookupField k r).isSome = true) :
    (lookupField k (applyWithChain chain r)).isSome = true := by
  induction chain with
  | nil => exact h
  | cons u rest ih =>
    simp only [applyWithChain]
    exact lookup_setField_isSome k u.key u.val (applyWithChain rest r) ih

/--
info: 'ZedVerify.ThetaRecordWithUnpack.lookup_applyWithChain_isSome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ThetaRecordWithUnpack.lookup_applyWithChain_isSome

theorem applyWithChain_eq_resolveNextField (chain : List WithUpdate) (r : List (Nat × Int)) (k : Nat)
    (hk : (lookupField k r).isSome = true) :
    lookupField k (applyWithChain chain r) = resolveNextField chain r k := by
  induction chain with
  | nil => rfl
  | cons u rest ih =>
    simp only [applyWithChain, resolveNextField, resolveChainUpdate]
    cases heq : (u.key == k)
    · rw [lookup_setField_other k u.key u.val (applyWithChain rest r) heq]; exact ih
    · have hkEq : u.key = k := beq_iff_eq.mp heq
      rw [hkEq]
      exact lookup_setField_same k u.val (applyWithChain rest r)
        (lookup_applyWithChain_isSome rest r k hk)

/--
info: 'ZedVerify.ThetaRecordWithUnpack.applyWithChain_eq_resolveNextField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ThetaRecordWithUnpack.applyWithChain_eq_resolveNextField

/-! ### Part 2: Schema & Exclusivity Soundness Conditions -/

theorem schemaValid_iff (schema : List Nat) (chain : List WithUpdate) :
    schemaValid schema chain = true ↔
      (!schema.isEmpty = true ∧ schema.length ≤ maxUnpackArity ∧
       noDupKeys schema = true ∧ allUpdatesKnown schema chain = true) := by
  simp [schemaValid, Bool.and_eq_true, and_assoc]

/--
info: 'ZedVerify.ThetaRecordWithUnpack.schemaValid_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ThetaRecordWithUnpack.schemaValid_iff

theorem siteAllowed_iff_no_remaining_use (bodyRid slot topVal : Nat)
    (chainNodes chainVals : List Nat) (s : UseSite) :
    siteAllowed bodyRid slot topVal chainNodes chainVals s = true ↔
      siteHasRemainingUse bodyRid slot topVal chainNodes chainVals s = false := by
  cases s with
  | resultSlot rid ri val =>
    simp only [siteAllowed, siteHasRemainingUse]
    cases chainVals.contains val <;>
      cases (rid == bodyRid && ri == slot + 1 && val == topVal) <;> decide
  | nodeInput rid nid isReturn inputs =>
    simp only [siteAllowed, siteHasRemainingUse]
    cases isReturn <;> cases chainNodes.contains nid <;>
      cases inputs.any (fun v => chainVals.contains v) <;> decide

/--
info: 'ZedVerify.ThetaRecordWithUnpack.siteAllowed_iff_no_remaining_use' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaRecordWithUnpack.siteAllowed_iff_no_remaining_use

theorem exclusive_implies_all_chain_nodes_dead (bodyRid slot topVal : Nat)
    (chainNodes chainVals : List Nat) (sites : List UseSite)
    (hexcl : chainIsExclusive bodyRid slot topVal chainNodes chainVals sites = true) :
    ∀ s ∈ sites, siteHasRemainingUse bodyRid slot topVal chainNodes chainVals s = false := by
  simp only [chainIsExclusive, Bool.and_eq_true, List.all_eq_true] at hexcl
  intro s hs
  exact (siteAllowed_iff_no_remaining_use bodyRid slot topVal chainNodes chainVals s).mp
    (hexcl.2 s hs)

/--
info: 'ZedVerify.ThetaRecordWithUnpack.exclusive_implies_all_chain_nodes_dead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ThetaRecordWithUnpack.exclusive_implies_all_chain_nodes_dead

theorem no_remaining_uses_implies_exclusive (bodyRid slot topVal : Nat)
    (chainNodes chainVals : List Nat) (sites : List UseSite)
    (hne : !chainVals.isEmpty = true) (htop : chainVals.contains topVal = true)
    (hdead : ∀ s ∈ sites, siteHasRemainingUse bodyRid slot topVal chainNodes chainVals s = false) :
    chainIsExclusive bodyRid slot topVal chainNodes chainVals sites = true := by
  simp only [chainIsExclusive, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨hne, htop⟩, fun s hs => ?_⟩
  exact (siteAllowed_iff_no_remaining_use bodyRid slot topVal chainNodes chainVals s).mpr
    (hdead s hs)

/--
info: 'ZedVerify.ThetaRecordWithUnpack.no_remaining_uses_implies_exclusive' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ThetaRecordWithUnpack.no_remaining_uses_implies_exclusive

theorem canUnpackRecordWith_iff (schema : List Nat) (updates : List WithUpdate)
    (bodyRid slot topVal : Nat) (chainNodes chainVals : List Nat) (sites : List UseSite) :
    canUnpackRecordWith schema updates bodyRid slot topVal chainNodes chainVals sites = true ↔
      (!updates.isEmpty = true ∧ schemaValid schema updates = true ∧
       chainIsExclusive bodyRid slot topVal chainNodes chainVals sites = true) := by
  simp [canUnpackRecordWith, Bool.and_eq_true, and_assoc]

/--
info: 'ZedVerify.ThetaRecordWithUnpack.canUnpackRecordWith_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ThetaRecordWithUnpack.canUnpackRecordWith_iff

/-! ### Part 3: Multi-State `Theta` Packed vs. Unpacked Bisimulation & `RC == 1` Reuse -/

structure PackedRec where
  tag : Int
  buf : List Int
deriving DecidableEq, Repr

structure PackedLoopState where
  st  : PackedRec
  sum : Int
deriving DecidableEq, Repr

structure UnpackedLoopState where
  tag : Int
  buf : List Int
  sum : Int
deriving DecidableEq, Repr

def unpackLoopState (p : PackedLoopState) : UnpackedLoopState :=
  { tag := p.st.tag, buf := p.st.buf, sum := p.sum }

def packLoopState (u : UnpackedLoopState) : PackedLoopState :=
  { st := { tag := u.tag, buf := u.buf }, sum := u.sum }

def stepPacked (i : Int) (p : PackedLoopState) : PackedLoopState :=
  let b1 := p.st.buf ++ [p.st.tag + i]
  let st1 : PackedRec := { tag := p.st.tag + 2, buf := b1 }
  { st := st1, sum := p.sum + st1.tag + (b1.length : Int) }

def stepUnpacked (i : Int) (u : UnpackedLoopState) : UnpackedLoopState :=
  let b1 := u.buf ++ [u.tag + i]
  let tag1 := u.tag + 2
  { tag := tag1, buf := b1, sum := u.sum + tag1 + (b1.length : Int) }

def runPacked (i : Int) : Nat → PackedLoopState → PackedLoopState
  | 0, p => p
  | n + 1, p => runPacked (i + 1) n (stepPacked i p)

def runUnpacked (i : Int) : Nat → UnpackedLoopState → UnpackedLoopState
  | 0, u => u
  | n + 1, u => runUnpacked (i + 1) n (stepUnpacked i u)

structure RcAccount where
  rc           : Nat
  cowClones    : Nat
  recordAllocs : Nat
deriving DecidableEq, Repr

def stepRcUnpacked (a : RcAccount) : RcAccount :=
  if a.rc == 1 then a else { rc := 1, cowClones := a.cowClones + 1, recordAllocs := a.recordAllocs }

def stepRcPacked (a : RcAccount) : RcAccount :=
  { rc := a.rc, cowClones := a.cowClones + 1, recordAllocs := a.recordAllocs + 1 }

def runRcUnpacked : Nat → RcAccount → RcAccount
  | 0, a => a
  | n + 1, a => runRcUnpacked n (stepRcUnpacked a)

def runRcPacked : Nat → RcAccount → RcAccount
  | 0, a => a
  | n + 1, a => runRcPacked n (stepRcPacked a)

theorem pack_unpack_loop_id (p : PackedLoopState) :
    packLoopState (unpackLoopState p) = p := by
  cases p with | mk st sum => cases st with | mk tag buf => rfl

/--
info: 'ZedVerify.ThetaRecordWithUnpack.pack_unpack_loop_id' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaRecordWithUnpack.pack_unpack_loop_id

theorem unpack_pack_loop_id (u : UnpackedLoopState) :
    unpackLoopState (packLoopState u) = u := by
  cases u with | mk tag buf sum => rfl

/--
info: 'ZedVerify.ThetaRecordWithUnpack.unpack_pack_loop_id' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaRecordWithUnpack.unpack_pack_loop_id

theorem step_packed_unpacked_commute (i : Int) (p : PackedLoopState) :
    unpackLoopState (stepPacked i p) = stepUnpacked i (unpackLoopState p) := by
  rfl

/--
info: 'ZedVerify.ThetaRecordWithUnpack.step_packed_unpacked_commute' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaRecordWithUnpack.step_packed_unpacked_commute

theorem run_unpacked_bisim_packed (n : Nat) (i : Int) (p : PackedLoopState) :
    runUnpacked i n (unpackLoopState p) = unpackLoopState (runPacked i n p) := by
  induction n generalizing i p with
  | zero => rfl
  | succ k ih =>
    simp only [runUnpacked, runPacked]
    rw [← step_packed_unpacked_commute, ih]

/--
info: 'ZedVerify.ThetaRecordWithUnpack.run_unpacked_bisim_packed' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaRecordWithUnpack.run_unpacked_bisim_packed

theorem pack_run_unpacked_eq_packed (n : Nat) (i : Int) (p : PackedLoopState) :
    packLoopState (runUnpacked i n (unpackLoopState p)) = runPacked i n p := by
  rw [run_unpacked_bisim_packed, pack_unpack_loop_id]

/--
info: 'ZedVerify.ThetaRecordWithUnpack.pack_run_unpacked_eq_packed' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaRecordWithUnpack.pack_run_unpacked_eq_packed

theorem runRcUnpacked_preserves_unique (n : Nat) :
    runRcUnpacked n { rc := 1, cowClones := 0, recordAllocs := 0 } =
      { rc := 1, cowClones := 0, recordAllocs := 0 } := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [runRcUnpacked, stepRcUnpacked]; exact ih

/--
info: 'ZedVerify.ThetaRecordWithUnpack.runRcUnpacked_preserves_unique' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaRecordWithUnpack.runRcUnpacked_preserves_unique

theorem runRcPacked_counts (n : Nat) (a : RcAccount) :
    (runRcPacked n a).cowClones = a.cowClones + n ∧
    (runRcPacked n a).recordAllocs = a.recordAllocs + n := by
  induction n generalizing a with
  | zero => simp [runRcPacked]
  | succ k ih =>
    simp only [runRcPacked, stepRcPacked]
    have h := ih { rc := a.rc, cowClones := a.cowClones + 1, recordAllocs := a.recordAllocs + 1 }
    dsimp only at h
    omega

/--
info: 'ZedVerify.ThetaRecordWithUnpack.runRcPacked_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ThetaRecordWithUnpack.runRcPacked_counts

/-! ### Part 4: Fail-Closed Negative Controls (Wave 4 Bug #8/#9 Counterexamples) -/

theorem neg_escape_other_theta_result_rejected :
    chainIsExclusive 10 1 100 [50] [100]
      [.resultSlot 10 2 100, .resultSlot 10 3 100] = false := by
  decide

/--
info: 'ZedVerify.ThetaRecordWithUnpack.neg_escape_other_theta_result_rejected' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaRecordWithUnpack.neg_escape_other_theta_result_rejected

theorem neg_escape_intermediate_result_rejected :
    chainIsExclusive 10 1 101 [51, 50] [101, 100] [.resultSlot 10 2 100] = false := by
  decide

/--
info: 'ZedVerify.ThetaRecordWithUnpack.neg_escape_intermediate_result_rejected' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaRecordWithUnpack.neg_escape_intermediate_result_rejected

theorem neg_escape_nested_region_result_rejected :
    chainIsExclusive 10 1 100 [50] [100]
      [.resultSlot 10 2 100, .resultSlot 20 2 100] = false := by
  decide

/--
info: 'ZedVerify.ThetaRecordWithUnpack.neg_escape_nested_region_result_rejected' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaRecordWithUnpack.neg_escape_nested_region_result_rejected

theorem neg_external_consumer_rejected :
    chainIsExclusive 10 1 100 [50] [100]
      [.resultSlot 10 2 100, .nodeInput 10 99 false [100]] = false := by
  decide

/--
info: 'ZedVerify.ThetaRecordWithUnpack.neg_external_consumer_rejected' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaRecordWithUnpack.neg_external_consumer_rejected

theorem neg_schema_violations_rejected :
    schemaValid [1, 1] [{ key := 1, val := 7 }] = false ∧
    schemaValid [1, 2] [{ key := 9, val := 7 }] = false ∧
    schemaValid [] [{ key := 1, val := 7 }] = false ∧
    schemaValid (List.range 33) [{ key := 0, val := 1 }] = false := by
  decide

/--
info: 'ZedVerify.ThetaRecordWithUnpack.neg_schema_violations_rejected' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaRecordWithUnpack.neg_schema_violations_rejected

theorem neg_wrong_update_order_diverges :
    let chain : List WithUpdate := [{ key := 1, val := 42 }, { key := 1, val := 7 }]
    let r : List (Nat × Int) := [(1, 0), (2, 5)]
    lookupField 1 (applyWithChain chain r) ≠
      lookupField 1 (applyWithChain chain.reverse r) := by
  decide

/--
info: 'ZedVerify.ThetaRecordWithUnpack.neg_wrong_update_order_diverges' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaRecordWithUnpack.neg_wrong_update_order_diverges

theorem neg_shared_rc2_forces_cow_clone :
    (stepRcUnpacked { rc := 2, cowClones := 0, recordAllocs := 0 }).cowClones = 1 ∧
    (stepRcUnpacked { rc := 1, cowClones := 0, recordAllocs := 0 }).cowClones = 0 := by
  decide

/--
info: 'ZedVerify.ThetaRecordWithUnpack.neg_shared_rc2_forces_cow_clone' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaRecordWithUnpack.neg_shared_rc2_forces_cow_clone

end ZedVerify.ThetaRecordWithUnpack
