/-
  Zero-Trust Lean 4 (`--trust=0`) Formal Proof:
  Mutual Tail-Call SCC Contification (`crates/zed-opt/src/contify_scc*`):
  (1) Tagged state-machine `Theta` loop preserves exact step-by-step evaluation
      semantics, termination, and fuel consumption (plus deterministic chain fast-path).
  (2) Bounded frame-slot allocation (`<= 32` slots, fail-closed at `33`) preserves
      variable liveness without intra-member aliasing.
  (3) `@cryptosafe` functions are strictly untouched (any SCC containing a
      `@cryptosafe` member fails closed; module pass preserves `@cryptosafe` bodies).
-/
namespace ZedVerify.ContifySccTail

/-! ## 1. Mutual Tail-Call SCC vs. Tagged State-Machine `Theta` Loop -/
inductive TailOutcome (α : Type) where
  | ret (val : α)
  | tailCall (callee : Nat) (nextArgs : List α)
  deriving DecidableEq, Repr

def evalMutual {α : Type} (sys : Nat → List α → TailOutcome α) :
    Nat → Nat → List α → Option (α × Nat)
  | 0, _, _ => none
  | n + 1, fid, args => match sys fid args with
      | .ret v => some (v, n)
      | .tailCall c nextArgs => evalMutual sys n c nextArgs

def setSlot {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: setSlot xs i v

def writeParams {α : Type} : List α → List Nat → List α → List α
  | slots, [], _ => slots
  | slots, _, [] => slots
  | slots, idx :: idxs, v :: vs => writeParams (setSlot slots idx v) idxs vs

def readParams {α : Type} (d : α) (slots : List α) (ps : List Nat) : List α :=
  ps.map (fun idx => slots.getD idx d)

structure ThetaState (α : Type) where
  cont : Bool
  tag : Nat
  slots : List α
  exitVal : Option α
  deriving DecidableEq, Repr

def thetaStep {α : Type} (d : α) (sys : Nat → List α → TailOutcome α)
    (paramSlots : Nat → List Nat) (st : ThetaState α) : ThetaState α :=
  let args := readParams d st.slots (paramSlots st.tag)
  match sys st.tag args with
  | .ret v => { cont := false, tag := st.tag, slots := st.slots, exitVal := some v }
  | .tailCall c nextArgs =>
      { cont := true, tag := c, slots := writeParams st.slots (paramSlots c) nextArgs, exitVal := st.exitVal }

def runTheta {α : Type} (d : α) (sys : Nat → List α → TailOutcome α)
    (paramSlots : Nat → List Nat) : Nat → ThetaState α → Option (α × Nat)
  | 0, _ => none
  | n + 1, st =>
      let next := thetaStep d sys paramSlots st
      if next.cont then runTheta d sys paramSlots n next
      else match next.exitVal with | some v => some (v, n) | none => none

def evalThetaWrapper {α : Type} (d : α) (sys : Nat → List α → TailOutcome α)
    (paramSlots : Nat → List Nat) (numSlots fuel entryFid : Nat) (entryArgs : List α) :
    Option (α × Nat) :=
  let initSlots := writeParams (List.replicate numSlots d) (paramSlots entryFid) entryArgs
  runTheta d sys paramSlots fuel { cont := true, tag := entryFid, slots := initSlots, exitVal := none }

theorem setSlot_length {α : Type} (slots : List α) (idx : Nat) (v : α) :
    (setSlot slots idx v).length = slots.length := by
  induction slots generalizing idx with
  | nil => rfl
  | cons x xs ih => cases idx with | zero => rfl | succ i => simp [setSlot, ih]
/-- info: 'ZedVerify.ContifySccTail.setSlot_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ContifySccTail.setSlot_length
theorem writeParams_length {α : Type} (slots : List α) (idxs : List Nat) (vs : List α) :
    (writeParams slots idxs vs).length = slots.length := by
  induction idxs generalizing slots vs with
  | nil => cases vs <;> rfl
  | cons idx rest ih => cases vs with | nil => rfl | cons v vt => simp [writeParams, ih, setSlot_length]
/-- info: 'ZedVerify.ContifySccTail.writeParams_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ContifySccTail.writeParams_length
theorem setSlot_getD_eq {α : Type} (slots : List α) (idx : Nat) (v d : α)
    (h : idx < slots.length) : (setSlot slots idx v).getD idx d = v := by
  induction slots generalizing idx with
  | nil => simp at h
  | cons x xs ih => cases idx with
      | zero => rfl
      | succ i => simp only [List.length_cons] at h; exact ih i (Nat.lt_of_succ_lt_succ h)
/-- info: 'ZedVerify.ContifySccTail.setSlot_getD_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ContifySccTail.setSlot_getD_eq
theorem setSlot_getD_ne {α : Type} (slots : List α) (i j : Nat) (v d : α) (hne : i ≠ j) :
    (setSlot slots i v).getD j d = slots.getD j d := by
  induction slots generalizing i j with
  | nil => rfl
  | cons x xs ih => cases i with
      | zero => cases j with | zero => exact absurd rfl hne | succ _ => rfl
      | succ i' => cases j with | zero => rfl | succ j' => exact ih i' j' (fun h => hne (congrArg Nat.succ h))
/-- info: 'ZedVerify.ContifySccTail.setSlot_getD_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ContifySccTail.setSlot_getD_ne
theorem writeParams_getD_not_mem {α : Type} (slots : List α) (idxs : List Nat) (vs : List α)
    (j : Nat) (d : α) (hnot : j ∉ idxs) :
    (writeParams slots idxs vs).getD j d = slots.getD j d := by
  induction idxs generalizing slots vs with
  | nil => cases vs <;> rfl
  | cons i rest ih => cases vs with
      | nil => rfl
      | cons v vt =>
          have hne : i ≠ j := fun h => hnot (h ▸ List.Mem.head rest)
          have hrest : j ∉ rest := fun hm => hnot (List.Mem.tail i hm)
          simp only [writeParams]; rw [ih (setSlot slots i v) vt hrest, setSlot_getD_ne slots i j v d hne]
/-- info: 'ZedVerify.ContifySccTail.writeParams_getD_not_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ContifySccTail.writeParams_getD_not_mem
theorem readParams_writeParams_no_alias {α : Type} (d : α) (slots : List α)
    (idxs : List Nat) (vs : List α) (hnodup : idxs.Nodup) (hlen : idxs.length = vs.length)
    (hbounds : ∀ idx ∈ idxs, idx < slots.length) :
    readParams d (writeParams slots idxs vs) idxs = vs := by
  induction idxs generalizing slots vs with
  | nil => cases vs with | nil => rfl | cons _ _ => simp at hlen
  | cons i rest ih => cases vs with
      | nil => simp at hlen
      | cons v vt =>
          rw [List.nodup_cons] at hnodup
          have hi : i < slots.length := hbounds i (List.Mem.head rest)
          have hrest_b : ∀ idx ∈ rest, idx < (setSlot slots i v).length := by
            intro idx hidx; rw [setSlot_length]; exact hbounds idx (List.Mem.tail i hidx)
          simp only [readParams, writeParams, List.map_cons]; congr 1
          · rw [writeParams_getD_not_mem (setSlot slots i v) rest vt i d hnodup.1]; exact setSlot_getD_eq slots i v d hi
          · exact ih (setSlot slots i v) vt hnodup.2 (Nat.succ.inj hlen) hrest_b
/-- info: 'ZedVerify.ContifySccTail.readParams_writeParams_no_alias' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ContifySccTail.readParams_writeParams_no_alias
def WellSlotted {α : Type} (sys : Nat → List α → TailOutcome α)
    (paramSlots : Nat → List Nat) (numSlots : Nat) : Prop :=
  (∀ f, (paramSlots f).Nodup) ∧ (∀ f idx, idx ∈ paramSlots f → idx < numSlots) ∧
  (∀ f args c nextArgs, sys f args = .tailCall c nextArgs → (paramSlots c).length = nextArgs.length)

theorem theta_step_bisim {α : Type} (d : α) (sys : Nat → List α → TailOutcome α)
    (paramSlots : Nat → List Nat) (numSlots : Nat) (hws : WellSlotted sys paramSlots numSlots)
    (fid : Nat) (args slots : List α) (hslots : slots.length = numSlots)
    (hread : readParams d slots (paramSlots fid) = args) :
    match sys fid args with
    | .ret v =>
        let st' := thetaStep d sys paramSlots { cont := true, tag := fid, slots := slots, exitVal := none }
        st'.cont = false ∧ st'.exitVal = some v
    | .tailCall c nextArgs =>
        let st' := thetaStep d sys paramSlots { cont := true, tag := fid, slots := slots, exitVal := none }
        st'.cont = true ∧ st'.tag = c ∧ st'.slots.length = numSlots ∧
          readParams d st'.slots (paramSlots c) = nextArgs := by
  unfold thetaStep; simp only [hread]
  cases hstep : sys fid args with
  | ret v => exact ⟨rfl, rfl⟩
  | tailCall c nextArgs =>
      refine ⟨rfl, rfl, by rw [writeParams_length, hslots], ?_⟩
      apply readParams_writeParams_no_alias d slots (paramSlots c) nextArgs (hws.1 c)
      · exact hws.2.2 fid args c nextArgs hstep
      · intro idx hidx; rw [hslots]; exact hws.2.1 c idx hidx
/-- info: 'ZedVerify.ContifySccTail.theta_step_bisim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ContifySccTail.theta_step_bisim
theorem theta_loop_exact_eval_and_fuel {α : Type} (d : α)
    (sys : Nat → List α → TailOutcome α) (paramSlots : Nat → List Nat) (numSlots : Nat)
    (hws : WellSlotted sys paramSlots numSlots) :
    ∀ (fuel fid : Nat) (args slots : List α),
      slots.length = numSlots → readParams d slots (paramSlots fid) = args →
      runTheta d sys paramSlots fuel { cont := true, tag := fid, slots := slots, exitVal := none } =
        evalMutual sys fuel fid args := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _; rfl
  | succ n ih =>
      intro fid args slots hslots hread; simp only [runTheta, evalMutual]
      have hbi := theta_step_bisim d sys paramSlots numSlots hws fid args slots hslots hread
      cases hstep : sys fid args with
      | ret v => rw [hstep] at hbi; simp only [hbi.1, Bool.false_eq_true, ↓reduceIte, hbi.2]
      | tailCall c nextArgs =>
          rw [hstep] at hbi; rcases hbi with ⟨hcont, _, hlen, hnext⟩; simp only [hcont, ↓reduceIte]
          have hst : thetaStep d sys paramSlots { cont := true, tag := fid, slots := slots, exitVal := none } =
              { cont := true, tag := c
              , slots := (thetaStep d sys paramSlots { cont := true, tag := fid, slots := slots, exitVal := none }).slots
              , exitVal := none } := by simp only [thetaStep, hread, hstep]
          rw [hst]; exact ih c nextArgs _ hlen hnext
/-- info: 'ZedVerify.ContifySccTail.theta_loop_exact_eval_and_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ContifySccTail.theta_loop_exact_eval_and_fuel
theorem contify_scc_wrapper_equiv {α : Type} (d : α)
    (sys : Nat → List α → TailOutcome α) (paramSlots : Nat → List Nat)
    (numSlots fuel entryFid : Nat) (entryArgs : List α)
    (hws : WellSlotted sys paramSlots numSlots) (harity : (paramSlots entryFid).length = entryArgs.length) :
    evalThetaWrapper d sys paramSlots numSlots fuel entryFid entryArgs =
      evalMutual sys fuel entryFid entryArgs := by
  unfold evalThetaWrapper
  have hlen : (writeParams (List.replicate numSlots d) (paramSlots entryFid) entryArgs).length = numSlots := by
    rw [writeParams_length, List.length_replicate]
  have hread : readParams d (writeParams (List.replicate numSlots d) (paramSlots entryFid) entryArgs)
      (paramSlots entryFid) = entryArgs := by
    apply readParams_writeParams_no_alias d (List.replicate numSlots d) (paramSlots entryFid) entryArgs (hws.1 entryFid) harity
    intro idx hidx; rw [List.length_replicate]; exact hws.2.1 entryFid idx hidx
  exact theta_loop_exact_eval_and_fuel d sys paramSlots numSlots hws fuel entryFid entryArgs _ hlen hread
/-- info: 'ZedVerify.ContifySccTail.contify_scc_wrapper_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ContifySccTail.contify_scc_wrapper_equiv
theorem contify_scc_termination_and_fuel_exact {α : Type} (d : α)
    (sys : Nat → List α → TailOutcome α) (paramSlots : Nat → List Nat)
    (numSlots fuel entryFid : Nat) (entryArgs : List α)
    (hws : WellSlotted sys paramSlots numSlots)
    (harity : (paramSlots entryFid).length = entryArgs.length) (v : α) (rem : Nat) :
    evalThetaWrapper d sys paramSlots numSlots fuel entryFid entryArgs = some (v, rem) ↔
      evalMutual sys fuel entryFid entryArgs = some (v, rem) := by
  rw [contify_scc_wrapper_equiv d sys paramSlots numSlots fuel entryFid entryArgs hws harity]
/--
info: 'ZedVerify.ContifySccTail.contify_scc_termination_and_fuel_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.ContifySccTail.contify_scc_termination_and_fuel_exact
def evalChainFused {α β : Type} (isBase : α → Bool) (baseVal : α → β) (step0 step1 : α → α) : Nat → α → Option β
  | 0, _ => none
  | n + 1, x => if isBase x then some (baseVal x) else evalChainFused isBase baseVal step0 step1 n (step1 (step0 x))

def evalChainMutual {α β : Type} (isBase : α → Bool) (baseVal : α → β) (step0 step1 : α → α) : Nat → Bool → α → Option β
  | 0, _, _ => none
  | n + 1, false, x => if isBase x then some (baseVal x) else evalChainMutual isBase baseVal step0 step1 n true (step0 x)
  | n + 1, true, x => evalChainMutual isBase baseVal step0 step1 n false (step1 x)

theorem contify_scc_chain_fast_path_equiv {α β : Type} (isBase : α → Bool) (baseVal : α → β)
    (step0 step1 : α → α) (k : Nat) (x : α) :
    evalChainFused isBase baseVal step0 step1 (k + 1) x =
      evalChainMutual isBase baseVal step0 step1 (2 * k + 1) false x := by
  induction k generalizing x with
  | zero => simp [evalChainFused, evalChainMutual]
  | succ k ih =>
      have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [h2]; simp only [evalChainFused, evalChainMutual]
      cases isBase x
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih (step1 (step0 x))
      · rfl
/-- info: 'ZedVerify.ContifySccTail.contify_scc_chain_fast_path_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ContifySccTail.contify_scc_chain_fast_path_equiv
/-! ## 2. Bounded Frame-Slot Allocation (`<= 32` Slots, Fail-Closed at `33`) -/
def maxSccSlots : Nat := 32
inductive SlotRepr where | unboxedScalar | heapRc | mixed deriving DecidableEq, Repr
structure SlotFact where
  tyTag : Nat
  repr : SlotRepr
  deriving DecidableEq, Repr

def findUnusedSlot (slots : List SlotFact) (used : List Nat) (fact : SlotFact) (idx : Nat := 0) : Option Nat :=
  match slots with
  | [] => none
  | sf :: rest => if !(used.contains idx) && sf == fact then some idx else findUnusedSlot rest used fact (idx + 1)

def allocMemberSlots (slots : List SlotFact) (used : List Nat) :
    List SlotFact → Option (List SlotFact × List Nat)
  | [] => some (slots, [])
  | f :: fs =>
      match findUnusedSlot slots used f with
      | some sIdx =>
          match allocMemberSlots slots (sIdx :: used) fs with
          | none => none | some (slots', rest) => some (slots', sIdx :: rest)
      | none =>
          if slots.length < maxSccSlots then
            match allocMemberSlots (slots ++ [f]) (slots.length :: used) fs with
            | none => none | some (slots', rest) => some (slots', slots.length :: rest)
          else none

def buildSharedSlotsAux (slots : List SlotFact) :
    List (List SlotFact) → Option (List SlotFact × List (List Nat))
  | [] => some (slots, [])
  | m :: ms =>
      match allocMemberSlots slots [] m with
      | none => none
      | some (slots1, mapping) =>
          match buildSharedSlotsAux slots1 ms with
          | none => none | some (slots2, rest) => some (slots2, mapping :: rest)

def buildSharedSlots (members : List (List SlotFact)) : Option (List SlotFact × List (List Nat)) :=
  buildSharedSlotsAux [] members

theorem findUnusedSlot_spec (slots : List SlotFact) (used : List Nat) (fact : SlotFact) (base idx : Nat)
    (h : findUnusedSlot slots used fact base = some idx) :
    idx ∉ used ∧ base ≤ idx ∧ idx < base + slots.length := by
  induction slots generalizing base with
  | nil => simp [findUnusedSlot] at h
  | cons sf rest ih =>
      simp only [findUnusedSlot] at h; split at h
      · rename_i hcond; injection h with heq; subst heq; simp at hcond; exact ⟨hcond.1, Nat.le_refl _, by simp⟩
      · rcases ih (base + 1) h with ⟨hnu, hge, hlt⟩
        exact ⟨hnu, Nat.le_trans (Nat.le_succ base) hge, by simp only [List.length_cons]; omega⟩
/-- info: 'ZedVerify.ContifySccTail.findUnusedSlot_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ContifySccTail.findUnusedSlot_spec
theorem allocMemberSlots_spec (slots : List SlotFact) (used : List Nat) (params : List SlotFact)
    (slots' : List SlotFact) (mapping : List Nat)
    (hinit : slots.length ≤ maxSccSlots) (hused : ∀ u ∈ used, u < slots.length)
    (h : allocMemberSlots slots used params = some (slots', mapping)) :
    slots.length ≤ slots'.length ∧ slots'.length ≤ maxSccSlots ∧ mapping.length = params.length ∧
      mapping.Nodup ∧ (∀ x ∈ mapping, x ∉ used ∧ x < slots'.length) := by
  induction params generalizing slots used slots' mapping with
  | nil =>
      simp only [allocMemberSlots, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨Nat.le_refl _, hinit, rfl, List.nodup_nil, fun _ hm => by cases hm⟩
  | cons f fs ih =>
      simp only [allocMemberSlots] at h
      cases hfind : findUnusedSlot slots used f with
      | some sIdx =>
          rw [hfind] at h; dsimp only at h
          have hfspec := findUnusedSlot_spec slots used f 0 sIdx hfind; simp only [Nat.zero_add] at hfspec
          have hused' : ∀ u ∈ sIdx :: used, u < slots.length := by
            intro u hu; cases hu with | head => exact hfspec.2.2 | tail _ hut => exact hused u hut
          cases hrec : allocMemberSlots slots (sIdx :: used) fs with
          | none => rw [hrec] at h; cases h
          | some res =>
              rw [hrec] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
              rcases ih slots (sIdx :: used) res.1 res.2 hinit hused' hrec with ⟨hgrow, hcap, hlen, hnd, hall⟩
              refine ⟨hgrow, hcap, by simp [hlen], List.nodup_cons.mpr ⟨fun hm => (hall sIdx hm).1 (List.Mem.head used), hnd⟩, ?_⟩
              intro x hx; cases hx with
              | head => exact ⟨hfspec.1, Nat.lt_of_lt_of_le hfspec.2.2 hgrow⟩
              | tail _ hxt => exact ⟨fun hm => (hall x hxt).1 (List.Mem.tail sIdx hm), (hall x hxt).2⟩
      | none =>
          rw [hfind] at h; dsimp only at h; split at h
          · rename_i hlt
            have hnew_cap : (slots ++ [f]).length ≤ maxSccSlots := by simp; omega
            have hlen1 : slots.length < (slots ++ [f]).length := by simp
            have hused' : ∀ u ∈ slots.length :: used, u < (slots ++ [f]).length := by
              intro u hu; cases hu with | head => exact hlen1 | tail _ hut => exact Nat.lt_trans (hused u hut) hlen1
            cases hrec : allocMemberSlots (slots ++ [f]) (slots.length :: used) fs with
            | none => rw [hrec] at h; cases h
            | some res =>
                rw [hrec] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                rcases ih (slots ++ [f]) (slots.length :: used) res.1 res.2 hnew_cap hused' hrec with ⟨hgrow, hcap, hlen, hnd, hall⟩
                refine ⟨Nat.le_of_lt (Nat.lt_of_lt_of_le hlen1 hgrow), hcap, by simp [hlen],
                  List.nodup_cons.mpr ⟨fun hm => (hall slots.length hm).1 (List.Mem.head used), hnd⟩, ?_⟩
                intro x hx; cases hx with
                | head => exact ⟨fun hm => Nat.lt_irrefl _ (hused _ hm), Nat.lt_of_lt_of_le hlen1 hgrow⟩
                | tail _ hxt => exact ⟨fun hm => (hall x hxt).1 (List.Mem.tail slots.length hm), (hall x hxt).2⟩
          · cases h
/-- info: 'ZedVerify.ContifySccTail.allocMemberSlots_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ContifySccTail.allocMemberSlots_spec
theorem buildSharedSlotsAux_spec (slots : List SlotFact) (members : List (List SlotFact))
    (slots' : List SlotFact) (mappings : List (List Nat))
    (hinit : slots.length ≤ maxSccSlots) (h : buildSharedSlotsAux slots members = some (slots', mappings)) :
    slots.length ≤ slots'.length ∧ slots'.length ≤ maxSccSlots ∧ mappings.length = members.length ∧
      (∀ i, i < members.length →
          let m := mappings.getD i []
          m.length = (members.getD i []).length ∧ m.Nodup ∧ ∀ x ∈ m, x < slots'.length) := by
  induction members generalizing slots slots' mappings with
  | nil =>
      simp only [buildSharedSlotsAux, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨Nat.le_refl _, hinit, rfl, fun _ hi => by cases hi⟩
  | cons mem ms ih =>
      simp only [buildSharedSlotsAux] at h
      cases ha : allocMemberSlots slots [] mem with
      | none => rw [ha] at h; cases h
      | some r1 =>
          rw [ha] at h; dsimp only at h
          have ha_s := allocMemberSlots_spec slots [] mem r1.1 r1.2 hinit (fun _ hm => by cases hm) ha
          cases hb : buildSharedSlotsAux r1.1 ms with
          | none => rw [hb] at h; cases h
          | some r2 =>
              rw [hb] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
              have hb_s := ih r1.1 r2.1 r2.2 ha_s.2.1 hb
              refine ⟨Nat.le_trans ha_s.1 hb_s.1, hb_s.2.1, by simp [hb_s.2.2.1], ?_⟩
              intro i hi; cases i with
              | zero => exact ⟨ha_s.2.2.1, ha_s.2.2.2.1, fun x hx => Nat.lt_of_lt_of_le (ha_s.2.2.2.2 x hx).2 hb_s.1⟩
              | succ j => exact hb_s.2.2.2 j (Nat.lt_of_succ_lt_succ hi)
/-- info: 'ZedVerify.ContifySccTail.buildSharedSlotsAux_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ContifySccTail.buildSharedSlotsAux_spec
theorem nodup_lt_length_le (k : Nat) : ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, x < k) → l.length ≤ k := by
  induction k with
  | zero => intro l _ hlt; cases l with | nil => exact Nat.le_refl 0 | cons x _ => exact absurd (hlt x (List.Mem.head _)) (Nat.not_lt_zero _)
  | succ k ih =>
      intro l hnd hlt; by_cases hmem : k ∈ l
      · have hlt' : ∀ x ∈ l.erase k, x < k := by
          intro x hx; have hne : x ≠ k := fun heq => hnd.not_mem_erase (heq ▸ hx)
          have hxk : x < k + 1 := hlt x (List.mem_of_mem_erase hx); omega
        have hle := ih (l.erase k) (hnd.erase k) hlt'; have hlen := List.length_erase_of_mem hmem; omega
      · have hlt' : ∀ x ∈ l, x < k := by
          intro x hx; have hne : x ≠ k := fun heq => hmem (heq ▸ hx); have := hlt x hx; omega
        exact Nat.le_trans (ih l hnd hlt') (Nat.le_succ k)
/-- info: 'ZedVerify.ContifySccTail.nodup_lt_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ContifySccTail.nodup_lt_length_le
theorem buildSharedSlots_fail_closed_over_32 (members : List (List SlotFact)) (i : Nat)
    (hi : i < members.length) (hgt : (members.getD i []).length > maxSccSlots) :
    buildSharedSlots members = none := by
  cases h : buildSharedSlots members with
  | none => rfl
  | some res =>
      exfalso; have hs := buildSharedSlotsAux_spec [] members res.1 res.2 (by decide) h
      rcases hs.2.2.2 i hi with ⟨hlen, hnd, hlt⟩
      have hle := nodup_lt_length_le res.1.length (res.2.getD i []) hnd hlt; omega
/--
info: 'ZedVerify.ContifySccTail.buildSharedSlots_fail_closed_over_32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.ContifySccTail.buildSharedSlots_fail_closed_over_32
theorem neg_slot_aliasing_breaks_liveness :
    readParams (0 : Int) (writeParams [0, 0] [0, 0] [10, 20]) [0, 0] ≠ [10, 20] := by decide
/-- info: 'ZedVerify.ContifySccTail.neg_slot_aliasing_breaks_liveness' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ContifySccTail.neg_slot_aliasing_breaks_liveness
def intSlot : SlotFact := { tyTag := 1, repr := .unboxedScalar }
theorem slots_32_accepted_33_rejected :
    (buildSharedSlots [List.replicate 32 intSlot]).isSome = true ∧
      buildSharedSlots [List.replicate 33 intSlot] = none := by decide
/-- info: 'ZedVerify.ContifySccTail.slots_32_accepted_33_rejected' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ContifySccTail.slots_32_accepted_33_rejected
/-! ## 3. `@cryptosafe` Protection & End-to-End Integration -/
structure FuncDef where
  fid : Nat
  bodyHash : Nat
  isCryptosafe : Bool
  isOtherProtected : Bool
  deriving DecidableEq, Repr

def isProtected (f : FuncDef) : Bool := f.isCryptosafe || f.isOtherProtected
def sccEligible (members : List FuncDef) : Bool :=
  decide (members.length ≥ 2) && members.all (fun f => !isProtected f)
def contifyModulePass (rewrite : FuncDef → FuncDef) (sccIds : List Nat)
    (sccMembers : List FuncDef) (funcs : List FuncDef) : List FuncDef :=
  if sccEligible sccMembers then
    funcs.map (fun f => if sccIds.contains f.fid && !isProtected f then rewrite f else f)
  else funcs

theorem cryptosafe_member_rejects_scc (members : List FuncDef) (f : FuncDef)
    (hmem : f ∈ members) (hcs : f.isCryptosafe = true) : sccEligible members = false := by
  unfold sccEligible isProtected; cases decide (members.length ≥ 2)
  · rfl
  · simp only [Bool.true_and, List.all_eq_false]; exact ⟨f, hmem, by simp [hcs]⟩
/-- info: 'ZedVerify.ContifySccTail.cryptosafe_member_rejects_scc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ContifySccTail.cryptosafe_member_rejects_scc
theorem cryptosafe_func_strictly_untouched (rewrite : FuncDef → FuncDef) (sccIds : List Nat)
    (sccMembers funcs : List FuncDef) (f : FuncDef) (hmem : f ∈ funcs) (hcs : f.isCryptosafe = true) :
    f ∈ contifyModulePass rewrite sccIds sccMembers funcs := by
  unfold contifyModulePass; split
  · exact List.mem_map.mpr ⟨f, hmem, by simp [isProtected, hcs]⟩
  · exact hmem
/-- info: 'ZedVerify.ContifySccTail.cryptosafe_func_strictly_untouched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ContifySccTail.cryptosafe_func_strictly_untouched
theorem cryptosafe_filter_invariant (rewrite : FuncDef → FuncDef) (sccIds : List Nat)
    (sccMembers funcs : List FuncDef) (hrw : ∀ g, (rewrite g).isCryptosafe = g.isCryptosafe) :
    (contifyModulePass rewrite sccIds sccMembers funcs).filter (·.isCryptosafe) =
      funcs.filter (·.isCryptosafe) := by
  unfold contifyModulePass; split
  · induction funcs with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.map_cons, List.filter_cons]
        cases hcs : x.isCryptosafe
        · cases hcond : (sccIds.contains x.fid && !isProtected x)
          · simp only [Bool.false_eq_true, ↓reduceIte, hcs, ih]
          · simp only [↓reduceIte, hrw x, hcs, ih, Bool.false_eq_true]
        · have hp : isProtected x = true := by simp [isProtected, hcs]
          simp only [hp, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hcs, ih]
  · rfl
/-- info: 'ZedVerify.ContifySccTail.cryptosafe_filter_invariant' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ContifySccTail.cryptosafe_filter_invariant
theorem neg_mixed_cryptosafe_scc_rejected :
    let evenFn : FuncDef := { fid := 0, bodyHash := 11, isCryptosafe := false, isOtherProtected := false }
    let oddFn  : FuncDef := { fid := 1, bodyHash := 22, isCryptosafe := true,  isOtherProtected := false }
    sccEligible [evenFn, oddFn] = false ∧
      contifyModulePass (fun f => { f with bodyHash := 999 }) [0, 1] [evenFn, oddFn] [evenFn, oddFn] =
        [evenFn, oddFn] := by decide
/-- info: 'ZedVerify.ContifySccTail.neg_mixed_cryptosafe_scc_rejected' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ContifySccTail.neg_mixed_cryptosafe_scc_rejected
theorem contify_scc_end_to_end_sound {α : Type} (d : α)
    (sys : Nat → List α → TailOutcome α) (members : List (List SlotFact))
    (slots : List SlotFact) (mappings : List (List Nat))
    (halloc : buildSharedSlots members = some (slots, mappings))
    (hclosed : ∀ f args c nextArgs, sys f args = .tailCall c nextArgs →
        c < members.length ∧ (members.getD c []).length = nextArgs.length)
    (fuel entryFid : Nat) (entryArgs : List α)
    (hentry : entryFid < members.length) (harity : (members.getD entryFid []).length = entryArgs.length) :
    slots.length ≤ maxSccSlots ∧
      evalThetaWrapper d sys (fun f => mappings.getD f []) slots.length fuel entryFid entryArgs =
        evalMutual sys fuel entryFid entryArgs := by
  have hs := buildSharedSlotsAux_spec [] members slots mappings (by decide) halloc
  have hws : WellSlotted sys (fun f => mappings.getD f []) slots.length := by
    refine ⟨?_, ?_, ?_⟩
    · intro f; by_cases hf : f < members.length
      · exact (hs.2.2.2 f hf).2.1
      · have hge : mappings.length ≤ f := by rw [hs.2.2.1]; omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    · intro f idx hidx; by_cases hf : f < members.length
      · exact (hs.2.2.2 f hf).2.2 idx hidx
      · have hge : mappings.length ≤ f := by rw [hs.2.2.1]; omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge] at hidx
    · intro f args c nextArgs hstep
      rcases hclosed f args c nextArgs hstep with ⟨hc, hlen⟩
      rw [(hs.2.2.2 c hc).1, hlen]
  refine ⟨hs.2.1, contify_scc_wrapper_equiv d sys (fun f => mappings.getD f []) slots.length fuel entryFid entryArgs hws ?_⟩
  rw [(hs.2.2.2 entryFid hentry).1, harity]
/-- info: 'ZedVerify.ContifySccTail.contify_scc_end_to_end_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ContifySccTail.contify_scc_end_to_end_sound
end ZedVerify.ContifySccTail
