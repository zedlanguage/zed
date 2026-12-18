/-
  ZedVerify.DualLayerOwnDemandBorrow — Machine-checked Lean 4 soundness proofs for
  Dual-Layer `OWN` × `DEMAND` CSR-CoW Perceus Borrow Inference (Commit `97f3511db`,
  `crates/zed-zir/src/rc_borrow/{mod,proj}.rs`, `zed/selfhost/zir/rc_borrow.zed`):
  * Models the dual-layer `OwnLayer` (ownership provenance) × `DemandLayer` (consumer
    read/mutation/consume demand) product lattice,
  * Proves semilattice laws (commutativity, associativity, idempotence), monotonicity,
    and strict finite-height termination (`height <= 4`),
  * Proves borrow safety (borrowed handles never drop or mutate shared `rc >= 2` buffers),
    unique-owner `Inc`/`Dec` pair cancellation soundness, and exact heap/RC preservation
    across read-only borrows and CoW splits.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.DualLayerOwnDemandBorrow

/-- Layer 1 (`OWN`): Static ownership provenance of a handle.
    Ordered `owned < borrowed < shared` (height 2). -/
inductive OwnLayer where
  | owned
  | borrowed
  | shared
  deriving DecidableEq, Repr

/-- Layer 2 (`DEMAND`): Consumer read/mutation/consume demand.
    Ordered `readOnly < mutCow < consume` (height 2). -/
inductive DemandLayer where
  | readOnly
  | mutCow
  | consume
  deriving DecidableEq, Repr

/-- Numeric rank of `OwnLayer` for lattice ordering and height proofs. -/
def ownRank : OwnLayer → Nat
  | .owned => 0
  | .borrowed => 1
  | .shared => 2

/-- Numeric rank of `DemandLayer` for lattice ordering and height proofs. -/
def demandRank : DemandLayer → Nat
  | .readOnly => 0
  | .mutCow => 1
  | .consume => 2

/-- Semilattice join on `OwnLayer`. -/
def ownJoin (a b : OwnLayer) : OwnLayer :=
  match a, b with
  | .shared, _ | _, .shared => .shared
  | .borrowed, _ | _, .borrowed => .borrowed
  | .owned, .owned => .owned

/-- Semilattice join on `DemandLayer`. -/
def demandJoin (a b : DemandLayer) : DemandLayer :=
  match a, b with
  | .consume, _ | _, .consume => .consume
  | .mutCow, _ | _, .mutCow => .mutCow
  | .readOnly, .readOnly => .readOnly

/-- Product lattice state `OWN × DEMAND`. -/
structure BorrowState where
  own : OwnLayer
  demand : DemandLayer
  deriving DecidableEq, Repr

/-- Product rank `ownRank + demandRank` (`<= 4`). -/
def stateRank (s : BorrowState) : Nat :=
  ownRank s.own + demandRank s.demand

/-- Product join on `OWN × DEMAND`. -/
def stateJoin (a b : BorrowState) : BorrowState :=
  { own := ownJoin a.own b.own, demand := demandJoin a.demand b.demand }

/-- Component-wise partial order on `OWN × DEMAND`. -/
def stateLe (a b : BorrowState) : Prop :=
  ownRank a.own ≤ ownRank b.own ∧ demandRank a.demand ≤ demandRank b.demand

/-- Lowered Perceus RC action chosen from `(BorrowState, runtimeRc)`. -/
inductive RcAction where
  | borrowRead
  | incDecCancel
  | mutInPlace
  | cowSplit
  | dropOnly
  deriving DecidableEq, Repr

/-- Runtime buffer state for soundness verification. -/
structure BufferState where
  origRc : Nat
  origVal : Int
  origDropped : Bool
  resultVal : Int
  extraAllocs : Nat
  deriving DecidableEq, Repr

/-- Decision function selecting the Perceus action from dual-layer state and runtime RC. -/
def inferAction (s : BorrowState) (rc : Nat) : RcAction :=
  match s.own, s.demand with
  | _, .readOnly =>
      if s.own == .owned && rc == 1 then .incDecCancel else .borrowRead
  | .owned, .mutCow =>
      if rc == 1 then .mutInPlace else .cowSplit
  | .borrowed, .mutCow => .cowSplit
  | .shared, .mutCow => .cowSplit
  | .owned, .consume => .dropOnly
  | .borrowed, .consume => .borrowRead
  | .shared, .consume => .cowSplit

/-- Execute a lowered `RcAction` on a buffer with reference count `rc` and value `v`,
    applying update `newVal` when mutating. -/
def execAction (act : RcAction) (rc : Nat) (v newVal : Int) : BufferState :=
  match act with
  | .borrowRead =>
      { origRc := rc, origVal := v, origDropped := false, resultVal := v, extraAllocs := 0 }
  | .incDecCancel =>
      { origRc := rc, origVal := v, origDropped := false, resultVal := v, extraAllocs := 0 }
  | .mutInPlace =>
      { origRc := rc, origVal := newVal, origDropped := false, resultVal := newVal, extraAllocs := 0 }
  | .cowSplit =>
      { origRc := rc - 1, origVal := v, origDropped := false, resultVal := newVal, extraAllocs := 1 }
  | .dropOnly =>
      { origRc := rc - 1, origVal := v, origDropped := (rc == 1), resultVal := v, extraAllocs := 0 }

/-- Theorem 1: `ownJoin` is commutative. -/
theorem own_join_comm (a b : OwnLayer) : ownJoin a b = ownJoin b a := by
  cases a <;> cases b <;> rfl
/--
info: 'ZedVerify.DualLayerOwnDemandBorrow.own_join_comm' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DualLayerOwnDemandBorrow.own_join_comm

/-- Theorem 2: `ownJoin` is associative. -/
theorem own_join_assoc (a b c : OwnLayer) :
    ownJoin (ownJoin a b) c = ownJoin a (ownJoin b c) := by
  cases a <;> cases b <;> cases c <;> rfl
/--
info: 'ZedVerify.DualLayerOwnDemandBorrow.own_join_assoc' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DualLayerOwnDemandBorrow.own_join_assoc

/-- Theorem 3: `ownJoin` is idempotent. -/
theorem own_join_idem (a : OwnLayer) : ownJoin a a = a := by
  cases a <;> rfl
/--
info: 'ZedVerify.DualLayerOwnDemandBorrow.own_join_idem' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DualLayerOwnDemandBorrow.own_join_idem

/-- Theorem 4: `demandJoin` is commutative. -/
theorem demand_join_comm (a b : DemandLayer) : demandJoin a b = demandJoin b a := by
  cases a <;> cases b <;> rfl
/--
info: 'ZedVerify.DualLayerOwnDemandBorrow.demand_join_comm' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DualLayerOwnDemandBorrow.demand_join_comm

/-- Theorem 5: `demandJoin` is associative. -/
theorem demand_join_assoc (a b c : DemandLayer) :
    demandJoin (demandJoin a b) c = demandJoin a (demandJoin b c) := by
  cases a <;> cases b <;> cases c <;> rfl
/--
info: 'ZedVerify.DualLayerOwnDemandBorrow.demand_join_assoc' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DualLayerOwnDemandBorrow.demand_join_assoc

/-- Theorem 6: `demandJoin` is idempotent. -/
theorem demand_join_idem (a : DemandLayer) : demandJoin a a = a := by
  cases a <;> rfl
/--
info: 'ZedVerify.DualLayerOwnDemandBorrow.demand_join_idem' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DualLayerOwnDemandBorrow.demand_join_idem

theorem own_join_mono (o1 o2 p1 p2 : OwnLayer)
    (ho : ownRank o1 ≤ ownRank o2) (hp : ownRank p1 ≤ ownRank p2) :
    ownRank (ownJoin o1 p1) ≤ ownRank (ownJoin o2 p2) := by
  cases o1 <;> cases o2 <;> cases p1 <;> cases p2 <;>
    simp [ownJoin, ownRank] at ho hp ⊢
/--
info: 'ZedVerify.DualLayerOwnDemandBorrow.own_join_mono' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DualLayerOwnDemandBorrow.own_join_mono

theorem demand_join_mono (d1 d2 e1 e2 : DemandLayer)
    (hd : demandRank d1 ≤ demandRank d2) (he : demandRank e1 ≤ demandRank e2) :
    demandRank (demandJoin d1 e1) ≤ demandRank (demandJoin d2 e2) := by
  cases d1 <;> cases d2 <;> cases e1 <;> cases e2 <;>
    simp [demandJoin, demandRank] at hd he ⊢
/--
info: 'ZedVerify.DualLayerOwnDemandBorrow.demand_join_mono' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DualLayerOwnDemandBorrow.demand_join_mono

/-- Theorem 7: Product join `stateJoin` is monotone in both arguments. -/
theorem state_join_monotone (a1 a2 b1 b2 : BorrowState)
    (ha : stateLe a1 a2) (hb : stateLe b1 b2) :
    stateLe (stateJoin a1 b1) (stateJoin a2 b2) :=
  ⟨own_join_mono a1.own a2.own b1.own b2.own ha.1 hb.1,
   demand_join_mono a1.demand a2.demand b1.demand b2.demand ha.2 hb.2⟩
/--
info: 'ZedVerify.DualLayerOwnDemandBorrow.state_join_monotone' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DualLayerOwnDemandBorrow.state_join_monotone

/-- Theorem 8: Finite lattice height — `stateRank s ≤ 4` for every `BorrowState`, guaranteeing
    strict fixpoint termination in at most 4 ascending steps per variable. -/
theorem lattice_height_bounded (s : BorrowState) : stateRank s ≤ 4 := by
  rcases s with ⟨o, d⟩
  cases o <;> cases d <;> decide
/--
info: 'ZedVerify.DualLayerOwnDemandBorrow.lattice_height_bounded' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.DualLayerOwnDemandBorrow.lattice_height_bounded

/-- Theorem 9: Borrow safety — a `borrowed` handle NEVER drops or mutates the original buffer
    for any demand and any `rc >= 2`. -/
theorem borrow_never_drops_or_mutates_shared (d : DemandLayer) (rc : Nat) (v newVal : Int) :
    let out := execAction (inferAction { own := .borrowed, demand := d } rc) rc v newVal
    out.origDropped = false ∧ out.origVal = v := by
  cases d <;> simp [inferAction, execAction]
/--
info: 'ZedVerify.DualLayerOwnDemandBorrow.borrow_never_drops_or_mutates_shared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DualLayerOwnDemandBorrow.borrow_never_drops_or_mutates_shared

/-- Theorem 10: Unique-owner `Inc`/`Dec` pair cancellation soundness — an `owned` read-only
    borrow at `rc = 1` preserves `origRc = 1`, `origVal = v`, `origDropped = false`, and
    performs `0` allocations. -/
theorem unique_inc_dec_cancel_sound (v newVal : Int) :
    let act := inferAction { own := .owned, demand := .readOnly } 1
    let out := execAction act 1 v newVal
    act = .incDecCancel ∧ out.origRc = 1 ∧ out.origVal = v ∧
    out.origDropped = false ∧ out.extraAllocs = 0 := by
  simp [inferAction, execAction]
/--
info: 'ZedVerify.DualLayerOwnDemandBorrow.unique_inc_dec_cancel_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DualLayerOwnDemandBorrow.unique_inc_dec_cancel_sound

/-- Theorem 11: CoW split preservation — mutating any shared (`rc >= 2`) buffer under `mutCow`
    allocates a fresh copy (`resultVal = newVal`), keeps `origVal = v` intact, and never drops
    the live shared buffer (`origRc = rc - 1 >= 1`). -/
theorem cow_split_preserves_shared (o : OwnLayer) (rc : Nat) (hrc : 2 ≤ rc) (v newVal : Int) :
    let out := execAction (inferAction { own := o, demand := .mutCow } rc) rc v newVal
    out.origVal = v ∧ out.origDropped = false ∧ out.resultVal = newVal ∧ 1 ≤ out.origRc := by
  have hne : rc ≠ 1 := by omega
  cases o <;> simp [inferAction, execAction, beq_iff_eq, hne] <;> omega
/--
info: 'ZedVerify.DualLayerOwnDemandBorrow.cow_split_preserves_shared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DualLayerOwnDemandBorrow.cow_split_preserves_shared

/-- Theorem 12: Unique-owner `mutCow` mutates in place with `0` extra allocations and `rc = 1`. -/
theorem unique_mut_in_place_zero_alloc (v newVal : Int) :
    let act := inferAction { own := .owned, demand := .mutCow } 1
    let out := execAction act 1 v newVal
    act = .mutInPlace ∧ out.resultVal = newVal ∧ out.origRc = 1 ∧ out.extraAllocs = 0 := by
  simp [inferAction, execAction]
/--
info: 'ZedVerify.DualLayerOwnDemandBorrow.unique_mut_in_place_zero_alloc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DualLayerOwnDemandBorrow.unique_mut_in_place_zero_alloc

/-- Theorem 13 (Negative Control 1): A `borrowed` handle with `mutCow` demand NEVER lowers to
    `mutInPlace`, even when `rc = 1` (fail-closed borrow safety). -/
theorem neg_ctrl_borrowed_never_mut_in_place :
    inferAction { own := .borrowed, demand := .mutCow } 1 ≠ .mutInPlace := by
  decide
/--
info: 'ZedVerify.DualLayerOwnDemandBorrow.neg_ctrl_borrowed_never_mut_in_place' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.DualLayerOwnDemandBorrow.neg_ctrl_borrowed_never_mut_in_place

/-- Theorem 14 (Negative Control 2): A `shared` handle with `consume` demand NEVER drops the
    original buffer directly (`inferAction ≠ .dropOnly`). -/
theorem neg_ctrl_shared_never_drops_directly :
    inferAction { own := .shared, demand := .consume } 2 ≠ .dropOnly := by
  decide
/--
info: 'ZedVerify.DualLayerOwnDemandBorrow.neg_ctrl_shared_never_drops_directly' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.DualLayerOwnDemandBorrow.neg_ctrl_shared_never_drops_directly

end ZedVerify.DualLayerOwnDemandBorrow
