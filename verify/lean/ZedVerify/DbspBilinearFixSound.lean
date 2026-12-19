/-
  Zero-Trust Lean 4 (`--trust=0`) Formal Proof for Issue #8:
  2D Bilinear Mutable-Edge `nested_fix` DBSP Incrementalization
  (`zed_rt_dbsp_fix_step_reach_edges`).
-/
namespace ZedVerify.DbspBilinearFixSound

/-! ## 1. `ZSet` Abelian Group Laws & Zero-Weight Canonicalization -/

abbrev ZSet (α : Type) := α → Int
def zzero {α : Type} : ZSet α := fun _ => 0
def zadd {α : Type} (a b : ZSet α) : ZSet α := fun k => a k + b k
def zneg {α : Type} (a : ZSet α) : ZSet α := fun k => -a k
def zsub {α : Type} (a b : ZSet α) : ZSet α := fun k => a k - b k
def zdistinct {α : Type} (a : ZSet α) : ZSet α := fun k => if 0 < a k then 1 else 0
def applyDelta {α : Type} (base delta : ZSet α) : ZSet α := zadd base delta

/-- Theorem 1: `ZSet` addition is associative. -/
theorem zadd_assoc {α : Type} (a b c : ZSet α) :
    zadd (zadd a b) c = zadd a (zadd b c) := by
  funext k; exact Int.add_assoc (a k) (b k) (c k)
/--
info: 'ZedVerify.DbspBilinearFixSound.zadd_assoc' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.zadd_assoc

/-- Theorem 2: `ZSet` addition is commutative. -/
theorem zadd_comm {α : Type} (a b : ZSet α) :
    zadd a b = zadd b a := by
  funext k; exact Int.add_comm (a k) (b k)
/--
info: 'ZedVerify.DbspBilinearFixSound.zadd_comm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.zadd_comm

/-- Theorem 3: `zzero` is the right identity for `zadd`. -/
theorem zadd_zero {α : Type} (a : ZSet α) :
    zadd a zzero = a := by
  funext k; exact Int.add_zero (a k)
/--
info: 'ZedVerify.DbspBilinearFixSound.zadd_zero' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.zadd_zero

/-- Theorem 4: `zzero` is the left identity for `zadd`. -/
theorem zero_zadd {α : Type} (a : ZSet α) :
    zadd zzero a = a := by
  funext k; exact Int.zero_add (a k)
/--
info: 'ZedVerify.DbspBilinearFixSound.zero_zadd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.zero_zadd

/-- Theorem 5: `zneg` is the right additive inverse. -/
theorem zadd_neg {α : Type} (a : ZSet α) :
    zadd a (zneg a) = zzero := by
  funext k; exact Int.add_right_neg (a k)
/--
info: 'ZedVerify.DbspBilinearFixSound.zadd_neg' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.zadd_neg

/-- Theorem 6: `zneg` is the left additive inverse. -/
theorem neg_zadd {α : Type} (a : ZSet α) :
    zadd (zneg a) a = zzero := by
  funext k; exact Int.add_left_neg (a k)
/--
info: 'ZedVerify.DbspBilinearFixSound.neg_zadd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.neg_zadd

/-- Theorem 7: `applyDelta base (zsub next base) = next` (telescoping). -/
theorem zadd_sub_cancel {α : Type} (base next : ZSet α) :
    zadd base (zsub next base) = next := by
  funext k; simp only [zadd, zsub]; omega
/--
info: 'ZedVerify.DbspBilinearFixSound.zadd_sub_cancel' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.zadd_sub_cancel

/-- Theorem 8: Subtracting `b` after adding `b` recovers `a`. -/
theorem zsub_add_cancel {α : Type} (a b : ZSet α) :
    zsub (zadd a b) b = a := by
  funext k; simp only [zsub, zadd]; omega
/--
info: 'ZedVerify.DbspBilinearFixSound.zsub_add_cancel' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.zsub_add_cancel

/-- Theorem 9: Self-subtraction yields `zzero`. -/
theorem zsub_self {α : Type} (a : ZSet α) :
    zsub a a = zzero := by
  funext k; exact Int.sub_self (a k)
/--
info: 'ZedVerify.DbspBilinearFixSound.zsub_self' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.zsub_self

structure ZEntry (α : Type) where
  key : α
  weight : Int
  deriving DecidableEq, Repr

def evalBatch {α : Type} [DecidableEq α] : List (ZEntry α) → ZSet α
  | [] => zzero
  | e :: rest => fun k => (if e.key = k then e.weight else 0) + evalBatch rest k

def canonicalize {α : Type} : List (ZEntry α) → List (ZEntry α)
  | [] => []
  | e :: rest => if e.weight = 0 then canonicalize rest else e :: canonicalize rest

/-- Theorem 10: Zero-weight canonicalization preserves exact `ZSet` semantics. -/
theorem evalBatch_canonicalize {α : Type} [DecidableEq α] (xs : List (ZEntry α)) :
    evalBatch (canonicalize xs) = evalBatch xs := by
  induction xs with
  | nil => rfl
  | cons e rest ih =>
      funext k
      by_cases hw : e.weight = 0 <;> simp [canonicalize, evalBatch, hw, ih]
/--
info: 'ZedVerify.DbspBilinearFixSound.evalBatch_canonicalize' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.evalBatch_canonicalize

/-- Theorem 11: Canonicalized `ZBatch` contains strictly zero-free weights. -/
theorem canonicalize_no_zeros {α : Type} (xs : List (ZEntry α)) :
    ∀ e ∈ canonicalize xs, e.weight ≠ 0 := by
  induction xs with
  | nil => intro e he; cases he
  | cons x rest ih =>
      intro e he
      by_cases hw : x.weight = 0
      · simp only [canonicalize, hw, ↓reduceIte] at he; exact ih e he
      · simp only [canonicalize, hw, ↓reduceIte, List.mem_cons] at he
        rcases he with rfl | hmem
        · exact hw
        · exact ih e hmem
/--
info: 'ZedVerify.DbspBilinearFixSound.canonicalize_no_zeros' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.canonicalize_no_zeros

/-- Theorem 12: Zero-weight canonicalization is idempotent. -/
theorem canonicalize_idempotent {α : Type} (xs : List (ZEntry α)) :
    canonicalize (canonicalize xs) = canonicalize xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      by_cases hw : x.weight = 0 <;> simp [canonicalize, hw, ih]
/--
info: 'ZedVerify.DbspBilinearFixSound.canonicalize_idempotent' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.canonicalize_idempotent

/-! ## 2. Exact 2D Bilinear Delta Identity & Reachability Join -/

structure BilinearJoin (A B C : Type) where
  join : ZSet A → ZSet B → ZSet C
  add_left : ∀ a1 a2 b, join (zadd a1 a2) b = zadd (join a1 b) (join a2 b)
  add_right : ∀ a b1 b2, join a (zadd b1 b2) = zadd (join a b1) (join a b2)

/-- Theorem 13: Bilinear join annihilates zero on the left. -/
theorem join_zero_left {A B C : Type} (op : BilinearJoin A B C) (b : ZSet B) :
    op.join zzero b = zzero := by
  have h := op.add_left zzero zzero b
  rw [zadd_zero] at h
  funext k; have hk := congrFun h k; simp only [zadd, zzero] at hk ⊢; omega
/--
info: 'ZedVerify.DbspBilinearFixSound.join_zero_left' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.join_zero_left

/-- Theorem 14: Bilinear join annihilates zero on the right. -/
theorem join_zero_right {A B C : Type} (op : BilinearJoin A B C) (a : ZSet A) :
    op.join a zzero = zzero := by
  have h := op.add_right a zzero zzero
  rw [zadd_zero] at h
  funext k; have hk := congrFun h k; simp only [zadd, zzero] at hk ⊢; omega
/--
info: 'ZedVerify.DbspBilinearFixSound.join_zero_right' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.join_zero_right

/-- Theorem 15: Bilinear join commutes with negation on the left. -/
theorem join_neg_left {A B C : Type} (op : BilinearJoin A B C) (a : ZSet A) (b : ZSet B) :
    op.join (zneg a) b = zneg (op.join a b) := by
  have h := op.add_left a (zneg a) b
  rw [zadd_neg, join_zero_left] at h
  funext k; have hk := congrFun h k; simp only [zadd, zneg, zzero] at hk ⊢; omega
/--
info: 'ZedVerify.DbspBilinearFixSound.join_neg_left' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.join_neg_left

/-- Theorem 16: Bilinear join commutes with negation on the right. -/
theorem join_neg_right {A B C : Type} (op : BilinearJoin A B C) (a : ZSet A) (b : ZSet B) :
    op.join a (zneg b) = zneg (op.join a b) := by
  have h := op.add_right a b (zneg b)
  rw [zadd_neg, join_zero_right] at h
  funext k; have hk := congrFun h k; simp only [zadd, zneg, zzero] at hk ⊢; omega
/--
info: 'ZedVerify.DbspBilinearFixSound.join_neg_right' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.join_neg_right

/-- Theorem 17: Bilinear join distributes over subtraction on the left. -/
theorem join_sub_left {A B C : Type} (op : BilinearJoin A B C) (a1 a2 : ZSet A) (b : ZSet B) :
    op.join (zsub a1 a2) b = zsub (op.join a1 b) (op.join a2 b) := by
  have hsub : zsub a1 a2 = zadd a1 (zneg a2) := by funext k; simp only [zsub, zadd, zneg]; omega
  rw [hsub, op.add_left, join_neg_left]
  funext k; simp only [zadd, zneg, zsub]; omega
/--
info: 'ZedVerify.DbspBilinearFixSound.join_sub_left' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.join_sub_left

/-- Theorem 18: Exact 3-term bilinear delta identity
    `delta(A ⋈ B) = (dA ⋈ B) + (A ⋈ dB) + (dA ⋈ dB)`. -/
theorem bilinear_delta_three_term {A B C : Type} (op : BilinearJoin A B C)
    (a dA : ZSet A) (b dB : ZSet B) :
    zsub (op.join (zadd a dA) (zadd b dB)) (op.join a b) =
      zadd (zadd (op.join dA b) (op.join a dB)) (op.join dA dB) := by
  rw [op.add_left, op.add_right, op.add_right]
  funext k; simp only [zsub, zadd]; omega
/--
info: 'ZedVerify.DbspBilinearFixSound.bilinear_delta_three_term' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.bilinear_delta_three_term

/-- Theorem 19: Exact 2-term semi-naive bilinear delta identity
    `delta(A ⋈ B) = (dA ⋈ B) + ((A + dA) ⋈ dB)`. -/
theorem bilinear_delta_two_term {A B C : Type} (op : BilinearJoin A B C)
    (a dA : ZSet A) (b dB : ZSet B) :
    zsub (op.join (zadd a dA) (zadd b dB)) (op.join a b) =
      zadd (op.join dA b) (op.join (zadd a dA) dB) := by
  rw [bilinear_delta_three_term, op.add_left]
  funext k; simp only [zadd]; omega
/--
info: 'ZedVerify.DbspBilinearFixSound.bilinear_delta_two_term' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.bilinear_delta_two_term

/-- Theorem 20: Simultaneous insertion + retraction bilinear delta identity. -/
theorem bilinear_delta_simul_insert_retract {A B C : Type} (op : BilinearJoin A B C)
    (a insA retA : ZSet A) (b insB retB : ZSet B) :
    zsub (op.join (zadd a (zsub insA retA)) (zadd b (zsub insB retB))) (op.join a b) =
      zadd (zadd (op.join (zsub insA retA) b) (op.join a (zsub insB retB)))
           (op.join (zsub insA retA) (zsub insB retB)) :=
  bilinear_delta_three_term op a (zsub insA retA) b (zsub insB retB)
/--
info: 'ZedVerify.DbspBilinearFixSound.bilinear_delta_simul_insert_retract' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.bilinear_delta_simul_insert_retract

/-- Theorem 21: Simultaneous retraction cancels double-retraction via `+(rA ⋈ rB)`. -/
theorem bilinear_delta_simul_retract {A B C : Type} (op : BilinearJoin A B C)
    (a rA : ZSet A) (b rB : ZSet B) :
    zsub (op.join (zsub a rA) (zsub b rB)) (op.join a b) =
      zadd (zsub (zneg (op.join rA b)) (op.join a rB)) (op.join rA rB) := by
  have ha : zsub a rA = zadd a (zneg rA) := by funext k; simp only [zsub, zadd, zneg]; omega
  have hb : zsub b rB = zadd b (zneg rB) := by funext k; simp only [zsub, zadd, zneg]; omega
  rw [ha, hb, bilinear_delta_three_term, join_neg_left, join_neg_right, join_neg_left, join_neg_right]
  funext k; simp only [zadd, zsub, zneg]; omega
/--
info: 'ZedVerify.DbspBilinearFixSound.bilinear_delta_simul_retract' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.bilinear_delta_simul_retract

/-- Theorem 22: Fact-map rebase decomposition
    `A1 ⋈ E1 - A0 ⋈ E0 = (A1 - A0) ⋈ E1 + A0 ⋈ (E1 - E0)`. -/
theorem fact_map_rebase_delta {A B C : Type} (op : BilinearJoin A B C)
    (a0 a1 : ZSet A) (e0 e1 : ZSet B) :
    zsub (op.join a1 e1) (op.join a0 e0) =
      zadd (op.join (zsub a1 a0) e1) (op.join a0 (zsub e1 e0)) := by
  have h1 := bilinear_delta_three_term op a0 (zsub a1 a0) e0 (zsub e1 e0)
  rw [zadd_sub_cancel, zadd_sub_cancel] at h1
  have h2 : op.join (zsub a1 a0) e1 =
      zadd (op.join (zsub a1 a0) e0) (op.join (zsub a1 a0) (zsub e1 e0)) := by
    conv => lhs; rw [← zadd_sub_cancel e0 e1]
    exact op.add_right (zsub a1 a0) e0 (zsub e1 e0)
  rw [h1, h2]
  funext k; simp only [zadd]; omega
/--
info: 'ZedVerify.DbspBilinearFixSound.fact_map_rebase_delta' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.fact_map_rebase_delta

def sumDom (dom : List Nat) (f : Nat → Int) : Int :=
  match dom with
  | [] => 0
  | u :: rest => f u + sumDom rest f

/-- Theorem 23: `sumDom` is additive in the summand function. -/
theorem sumDom_add (dom : List Nat) (f g : Nat → Int) :
    sumDom dom (fun u => f u + g u) = sumDom dom f + sumDom dom g := by
  induction dom with
  | nil => rfl
  | cons u rest ih => simp only [sumDom, ih]; omega
/--
info: 'ZedVerify.DbspBilinearFixSound.sumDom_add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.sumDom_add

def reachJoinFn (dom : List Nat) (x : ZSet (Nat × Nat)) (e : ZSet (Nat × Nat)) :
    ZSet (Nat × Nat) :=
  fun (v, p) => sumDom dom (fun u => x (u, p) * e (u, v))

/-- Theorem 24: Concrete `reachJoinFn` is additive in `X` (left linearity). -/
theorem reachJoinFn_add_left (dom : List Nat) (x1 x2 : ZSet (Nat × Nat)) (e : ZSet (Nat × Nat)) :
    reachJoinFn dom (zadd x1 x2) e = zadd (reachJoinFn dom x1 e) (reachJoinFn dom x2 e) := by
  funext ⟨v, p⟩; simp only [reachJoinFn, zadd]
  have hmul : (fun u => (x1 (u, p) + x2 (u, p)) * e (u, v)) =
      (fun u => x1 (u, p) * e (u, v) + x2 (u, p) * e (u, v)) := by
    funext u; exact Int.add_mul (x1 (u, p)) (x2 (u, p)) (e (u, v))
  rw [hmul, sumDom_add]
/--
info: 'ZedVerify.DbspBilinearFixSound.reachJoinFn_add_left' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.reachJoinFn_add_left

/-- Theorem 25: Concrete `reachJoinFn` is additive in `E` (right linearity). -/
theorem reachJoinFn_add_right (dom : List Nat) (x : ZSet (Nat × Nat)) (e1 e2 : ZSet (Nat × Nat)) :
    reachJoinFn dom x (zadd e1 e2) = zadd (reachJoinFn dom x e1) (reachJoinFn dom x e2) := by
  funext ⟨v, p⟩; simp only [reachJoinFn, zadd]
  have hmul : (fun u => x (u, p) * (e1 (u, v) + e2 (u, v))) =
      (fun u => x (u, p) * e1 (u, v) + x (u, p) * e2 (u, v)) := by
    funext u; exact Int.mul_add (x (u, p)) (e1 (u, v)) (e2 (u, v))
  rw [hmul, sumDom_add]
/--
info: 'ZedVerify.DbspBilinearFixSound.reachJoinFn_add_right' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.reachJoinFn_add_right

def reachJoin (dom : List Nat) : BilinearJoin (Nat × Nat) (Nat × Nat) (Nat × Nat) where
  join := reachJoinFn dom
  add_left := reachJoinFn_add_left dom
  add_right := reachJoinFn_add_right dom

/-! ## 3. Fixed-Point Convergence & `incremental == batch` Invariant -/

def batchP {K E : Type} (op : BilinearJoin K E K) (S : ZSet K) (Erel : ZSet E) : Nat → ZSet K
  | 0 => S
  | c + 1 => zadd S (op.join (zdistinct (batchP op S Erel c)) Erel)

def batchX {K E : Type} (op : BilinearJoin K E K) (S : ZSet K) (Erel : ZSet E) (c : Nat) : ZSet K :=
  zdistinct (batchP op S Erel c)

structure IncScratch (K : Type) where
  accA : ZSet K
  curD : ZSet K
  prevDX : ZSet K

def incRun {K E : Type} (op : BilinearJoin K E K)
    (S : ZSet K) (Erel : ZSet E) (dS : ZSet K) (dE : ZSet E) : Nat → IncScratch K
  | 0 => { accA := dS, curD := dS, prevDX := zzero }
  | c + 1 =>
      let st := incRun op S Erel dS dE c
      let pOld := batchP op S Erel c
      let xOld := zdistinct pOld
      let xNew := zdistinct (applyDelta pOld st.curD)
      let curDX := zsub xNew xOld
      let nextA := zadd st.accA (op.join (zsub curDX st.prevDX) Erel)
      let nextB := op.join xNew dE
      { accA := nextA, curD := zadd nextA nextB, prevDX := curDX }

def incStep {K E : Type} (op : BilinearJoin K E K)
    (S : ZSet K) (Erel : ZSet E) (dS : ZSet K) (dE : ZSet E) (c : Nat) : ZSet K :=
  (incRun op S Erel dS dE c).curD

def incDistinctDelta {K E : Type} (op : BilinearJoin K E K)
    (S : ZSet K) (Erel : ZSet E) (dS : ZSet K) (dE : ZSet E) (c : Nat) : ZSet K :=
  zsub (zdistinct (applyDelta (batchP op S Erel c) (incStep op S Erel dS dE c)))
       (batchX op S Erel c)

/-- Theorem 26: Master inductive invariant of 2D bilinear `nested_fix` scratch state. -/
theorem inc_scratch_invariant {K E : Type} (op : BilinearJoin K E K)
    (S : ZSet K) (Erel : ZSet E) (dS : ZSet K) (dE : ZSet E) (c : Nat) :
    let st := incRun op S Erel dS dE c
    st.accA = zadd dS (op.join st.prevDX Erel) ∧
    applyDelta (batchP op S Erel c) st.curD = batchP op (zadd S dS) (zadd Erel dE) c := by
  induction c with
  | zero =>
      refine ⟨?_, rfl⟩
      simp only [incRun, join_zero_left, zadd_zero]
  | succ c ih =>
      rcases ih with ⟨hA, hP⟩
      dsimp only [incRun, applyDelta, batchP] at hA hP ⊢
      have hxNew : zdistinct (zadd (batchP op S Erel c) (incRun op S Erel dS dE c).curD) =
          zdistinct (batchP op (zadd S dS) (zadd Erel dE) c) :=
        congrArg zdistinct hP
      have hNextA :
          zadd (incRun op S Erel dS dE c).accA
               (op.join (zsub (zsub (zdistinct (zadd (batchP op S Erel c) (incRun op S Erel dS dE c).curD))
                                    (zdistinct (batchP op S Erel c)))
                              (incRun op S Erel dS dE c).prevDX) Erel) =
          zadd dS (op.join (zsub (zdistinct (zadd (batchP op S Erel c) (incRun op S Erel dS dE c).curD))
                                 (zdistinct (batchP op S Erel c))) Erel) := by
        rw [hA, join_sub_left]; funext k; simp only [zadd, zsub]; omega
      refine ⟨hNextA, ?_⟩
      rw [hNextA]
      have hBil := bilinear_delta_two_term op
        (zdistinct (batchP op S Erel c))
        (zsub (zdistinct (zadd (batchP op S Erel c) (incRun op S Erel dS dE c).curD))
              (zdistinct (batchP op S Erel c)))
        Erel dE
      rw [zadd_sub_cancel] at hBil
      rw [← hxNew]
      funext k; have hk := congrFun hBil k; simp only [zadd, zsub] at hk ⊢; omega
/--
info: 'ZedVerify.DbspBilinearFixSound.inc_scratch_invariant' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.inc_scratch_invariant

/-- Theorem 27: Core `incremental == batch` trace invariant. -/
theorem inc_eq_batch {K E : Type} (op : BilinearJoin K E K)
    (S : ZSet K) (Erel : ZSet E) (dS : ZSet K) (dE : ZSet E) (c : Nat) :
    applyDelta (batchP op S Erel c) (incStep op S Erel dS dE c) =
      batchP op (zadd S dS) (zadd Erel dE) c :=
  (inc_scratch_invariant op S Erel dS dE c).2
/--
info: 'ZedVerify.DbspBilinearFixSound.inc_eq_batch' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.inc_eq_batch

/-- Theorem 28: Core `incremental == batch` distinct output invariant. -/
theorem inc_distinct_eq_batch {K E : Type} (op : BilinearJoin K E K)
    (S : ZSet K) (Erel : ZSet E) (dS : ZSet K) (dE : ZSet E) (c : Nat) :
    applyDelta (batchX op S Erel c) (incDistinctDelta op S Erel dS dE c) =
      batchX op (zadd S dS) (zadd Erel dE) c := by
  simp only [incDistinctDelta, batchX]
  rw [applyDelta, zadd_sub_cancel]
  exact congrArg zdistinct (inc_eq_batch op S Erel dS dE c)
/--
info: 'ZedVerify.DbspBilinearFixSound.inc_distinct_eq_batch' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.inc_distinct_eq_batch

/-- Theorem 29: Fixed-point stability — once `P[k + 1] = P[k]`, all later steps stay equal. -/
theorem batch_fixpoint_stable {K E : Type} (op : BilinearJoin K E K)
    (S : ZSet K) (Erel : ZSet E) (k : Nat)
    (hfp : batchP op S Erel (k + 1) = batchP op S Erel k) :
    ∀ m, batchP op S Erel (k + m) = batchP op S Erel k := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
      have hstep : batchP op S Erel (k + (m + 1)) =
          zadd S (op.join (zdistinct (batchP op S Erel (k + m))) Erel) := rfl
      rw [hstep, ih]; exact hfp
/--
info: 'ZedVerify.DbspBilinearFixSound.batch_fixpoint_stable' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.batch_fixpoint_stable

/-- Theorem 30: Stopping rule soundness (`D_{k+1} = D_k` at `k >= prev_depth`). -/
theorem inc_stop_rule_sound {K E : Type} (op : BilinearJoin K E K)
    (S : ZSet K) (Erel : ZSet E) (dS : ZSet K) (dE : ZSet E) (k : Nat)
    (hprev : batchP op S Erel (k + 1) = batchP op S Erel k)
    (hdelta : incStep op S Erel dS dE (k + 1) = incStep op S Erel dS dE k) :
    batchP op (zadd S dS) (zadd Erel dE) (k + 1) =
      batchP op (zadd S dS) (zadd Erel dE) k := by
  rw [← inc_eq_batch op S Erel dS dE (k + 1), ← inc_eq_batch op S Erel dS dE k, hprev, hdelta]
/--
info: 'ZedVerify.DbspBilinearFixSound.inc_stop_rule_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.inc_stop_rule_sound

/-- Theorem 31: Converged `incremental == batch` fixpoint equivalence for all `m`. -/
theorem inc_fixpoint_converged_eq_batch {K E : Type} (op : BilinearJoin K E K)
    (S : ZSet K) (Erel : ZSet E) (dS : ZSet K) (dE : ZSet E) (k : Nat)
    (hprev : batchP op S Erel (k + 1) = batchP op S Erel k)
    (hdelta : incStep op S Erel dS dE (k + 1) = incStep op S Erel dS dE k) :
    ∀ m, applyDelta (batchP op S Erel k) (incStep op S Erel dS dE k) =
      batchP op (zadd S dS) (zadd Erel dE) (k + m) := by
  intro m
  have hfp := inc_stop_rule_sound op S Erel dS dE k hprev hdelta
  rw [batch_fixpoint_stable op (zadd S dS) (zadd Erel dE) k hfp m]
  exact inc_eq_batch op S Erel dS dE k
/--
info: 'ZedVerify.DbspBilinearFixSound.inc_fixpoint_converged_eq_batch' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.inc_fixpoint_converged_eq_batch

/-- Theorem 32: Two-wave telescoping matches batch recomputation. -/
theorem inc_two_waves_eq_batch {K E : Type} (op : BilinearJoin K E K)
    (S : ZSet K) (Erel : ZSet E) (dS1 dS2 : ZSet K) (dE1 dE2 : ZSet E) (c : Nat) :
    applyDelta
      (applyDelta (batchP op S Erel c) (incStep op S Erel dS1 dE1 c))
      (incStep op (zadd S dS1) (zadd Erel dE1) dS2 dE2 c) =
      batchP op (zadd (zadd S dS1) dS2) (zadd (zadd Erel dE1) dE2) c := by
  rw [inc_eq_batch, inc_eq_batch]
/--
info: 'ZedVerify.DbspBilinearFixSound.inc_two_waves_eq_batch' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.inc_two_waves_eq_batch

/-- Theorem 33: Zero-delta wave (`dS = 0`, `dE = 0`) emits strictly zero trace delta. -/
theorem inc_zero_wave_noop {K E : Type} (op : BilinearJoin K E K)
    (S : ZSet K) (Erel : ZSet E) (c : Nat) :
    incStep op S Erel zzero zzero c = zzero := by
  have h := inc_eq_batch op S Erel zzero zzero c
  rw [zadd_zero, zadd_zero] at h
  funext k; have hk := congrFun h k; simp only [applyDelta, zadd, zzero] at hk ⊢; omega
/--
info: 'ZedVerify.DbspBilinearFixSound.inc_zero_wave_noop' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.inc_zero_wave_noop

/-! ## 4. Fail-Closed Negative Controls -/

/-- Theorem 34 (Negative Control 1): Omitting `dA ⋈ dB` fails when both deltas are nonzero. -/
theorem neg_linear_delta_omits_cross_term :
    let op := reachJoin [0]
    let dA : ZSet (Nat × Nat) := fun k => if k = (0, 0) then 1 else 0
    let dB : ZSet (Nat × Nat) := fun k => if k = (0, 1) then 1 else 0
    zsub (op.join (zadd zzero dA) (zadd zzero dB)) (op.join zzero zzero) ≠
      zadd (op.join dA zzero) (op.join zzero dB) := by
  dsimp only; intro h
  have hk := congrFun h (1, 0)
  simp [reachJoin, reachJoinFn, sumDom, zsub, zadd, zzero] at hk
/--
info: 'ZedVerify.DbspBilinearFixSound.neg_linear_delta_omits_cross_term' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.neg_linear_delta_omits_cross_term

/-- Theorem 35 (Negative Control 2): `zdistinct` is non-linear. -/
theorem neg_distinct_not_linear :
    let a : ZSet Nat := fun _ => 1
    zdistinct (zadd a a) ≠ zadd (zdistinct a) (zdistinct a) := by
  dsimp only; intro h
  have hk := congrFun h 0
  simp [zdistinct, zadd] at hk
/--
info: 'ZedVerify.DbspBilinearFixSound.neg_distinct_not_linear' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.neg_distinct_not_linear

/-- Theorem 36 (Negative Control 3): Premature stop before previous wave depth misses propagation. -/
theorem neg_premature_stop_misses_propagation :
    let op := reachJoin [0, 1]
    let S : ZSet (Nat × Nat) := fun k => if k = (0, 0) then 1 else 0
    let Erel : ZSet (Nat × Nat) := fun k => if k = (0, 1) then 1 else 0
    incStep op S Erel zzero zzero 1 = incStep op S Erel zzero zzero 0 ∧
      batchP op (zadd S zzero) (zadd Erel zzero) 1 ≠ batchP op (zadd S zzero) (zadd Erel zzero) 0 := by
  dsimp only; refine ⟨?_, ?_⟩
  · rw [inc_zero_wave_noop, inc_zero_wave_noop]
  · intro h
    have hk := congrFun h (1, 0)
    simp [batchP, reachJoin, reachJoinFn, sumDom, zdistinct, zadd, zzero] at hk
/--
info: 'ZedVerify.DbspBilinearFixSound.neg_premature_stop_misses_propagation' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspBilinearFixSound.neg_premature_stop_misses_propagation

end ZedVerify.DbspBilinearFixSound
